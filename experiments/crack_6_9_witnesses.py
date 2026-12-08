#!/usr/bin/env python3
"""
Parallel Single-Prime Witness Cracker for the 12 hard (6, 9, n3) Erdős #1108 cases:
    n3 in {42, 43, 50, 58, 63, 71, 74, 82, 84, 96, 99, 146}
    F(n3) = 6! + 9! + n3! = 720 * (505 + prod_{j=7}^{n3} j)

Features:
  - Exact perfect-power exclusion for all k >= 2 via exact integer roots + v_2(F)=4, v_3(F)=2.
  - Freestanding C11 multi-limb CIOS Montgomery arithmetic DLL (compiled to `%TEMP%`, zero
    binaries in the repository) implementing:
      * Fast trial division
      * Brent Pollard-rho
      * Pollard p-1 (Stage 1 + prime-difference Stage 2 up to B2 = 1e8)
      * Williams p+1 (Lucas chain Stage 1 + D=210 BSGS Stage 2)
      * Montgomery-curve ECM (Suyama parametrization, Stage 1 + D=2310 BSGS Stage 2 up to B2 = 1e8)
  - Shared prime table up to 100,000,000 written once to `%TEMP%/primes_1e8.bin`.
  - Modes:
      * `--all12` (default): 12-way parallel search across all 12 targets (60s/target).
      * `--sprint`: 24-core concentrated sprint (strict 300s wall-clock cap, dynamic worker
        reassignment upon cracking any target) on the 4 hardest targets {58, 74, 84, 146}.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import ctypes
import json
import math
import multiprocessing
import os
import random
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import sympy

ALL_12_TARGETS = [42, 43, 50, 58, 63, 71, 74, 82, 84, 96, 99, 146]
SPRINT_4_TARGETS = [58, 74, 84, 146]

KNOWN_WITNESSES_12 = {
    42: {"cofactor_bits": 159, "witness_p": 224851164719, "method": "brent_rho(c=3)"},
    43: {"cofactor_bits": 164, "witness_p": 1007007933395127259127309, "method": "ecm(B1=150000,B2=15000000,curve#107)"},
    50: {"cofactor_bits": 203, "witness_p": 17095322507171, "method": "pollard_pm1(5e5,2e7)"},
    58: {"cofactor_bits": 249, "witness_p": 357934045341816211688951263, "method": "ecm_D2310(B1=1000000,B2=50000000,sigma=627862585790)"},
    63: {"cofactor_bits": 279, "witness_p": 729303641147, "method": "brent_rho(c=7)"},
    71: {"cofactor_bits": 327, "witness_p": 2356201495035811693, "method": "ecm(B1=50000,B2=5000000,curve#59)"},
    74: {"cofactor_bits": 346, "witness_p": 3938671678062424666016013686883455959, "method": "ecm_D2310(B1=5000000,B2=150000000,w=1,sigma=35009829151124)"},
    82: {"cofactor_bits": 396, "witness_p": 812277762882511438889, "method": "ecm(B1=50000,B2=5000000,curve#45)"},
    84: {"cofactor_bits": 409, "witness_p": 317427536306878481047336248587186207063531, "method": "ecm_D2310(B1=11000000,B2=200000000,w=19,sigma=68510254818370)"},
    96: {"cofactor_bits": 487, "witness_p": 259320579857, "method": "brent_rho(c=7)"},
    99: {"cofactor_bits": 507, "witness_p": 176770861836519815589743, "method": "ecm(B1=150000,B2=15000000,curve#114)"},
    146: {"cofactor_bits": 819, "witness_p": 273427611778462710604630921, "method": "ecm_D2310(B1=1000000,B2=50000000,sigma=191011636933)"},
}

C_SOURCE = r"""
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#define MAX_LIMBS 16

typedef struct {
    uint64_t x[MAX_LIMBS];
    uint64_t z[MAX_LIMBS];
} Point;

static inline void limb_copy(uint64_t *dst, const uint64_t *src, int k) {
    for (int i = 0; i < k; i++) dst[i] = src[i];
}

static inline bool limb_is_zero(const uint64_t *a, int k) {
    uint64_t acc = 0;
    for (int i = 0; i < k; i++) acc |= a[i];
    return acc == 0;
}

static inline bool limb_is_one(const uint64_t *a, int k) {
    if (a[0] != 1ULL) return false;
    uint64_t acc = 0;
    for (int i = 1; i < k; i++) acc |= a[i];
    return acc == 0;
}

static inline int limb_cmp(const uint64_t *a, const uint64_t *b, int k) {
    for (int i = k - 1; i >= 0; i--) {
        if (a[i] != b[i]) return (a[i] > b[i]) ? 1 : -1;
    }
    return 0;
}

static inline uint64_t limb_add_raw(uint64_t *r, const uint64_t *a, const uint64_t *b, int k) {
    unsigned __int128 c = 0;
    for (int i = 0; i < k; i++) {
        unsigned __int128 s = (unsigned __int128)a[i] + b[i] + c;
        r[i] = (uint64_t)s;
        c = s >> 64;
    }
    return (uint64_t)c;
}

static inline uint64_t limb_sub_raw(uint64_t *r, const uint64_t *a, const uint64_t *b, int k) {
    unsigned __int128 bw = 0;
    for (int i = 0; i < k; i++) {
        unsigned __int128 ai = a[i];
        unsigned __int128 bi = (unsigned __int128)b[i] + bw;
        if (ai >= bi) {
            r[i] = (uint64_t)(ai - bi);
            bw = 0;
        } else {
            r[i] = (uint64_t)((((unsigned __int128)1 << 64) + ai) - bi);
            bw = 1;
        }
    }
    return (uint64_t)bw;
}

static inline void mont_add(uint64_t *r, const uint64_t *a, const uint64_t *b, const uint64_t *mod, int k) {
    uint64_t c = limb_add_raw(r, a, b, k);
    if (c || limb_cmp(r, mod, k) >= 0) {
        limb_sub_raw(r, r, mod, k);
    }
}

static inline void mont_sub(uint64_t *r, const uint64_t *a, const uint64_t *b, const uint64_t *mod, int k) {
    uint64_t bw = limb_sub_raw(r, a, b, k);
    if (bw) {
        limb_add_raw(r, r, mod, k);
    }
}

static uint64_t mont_n0inv(uint64_t n0) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; i++) {
        inv *= 2ULL - n0 * inv;
    }
    return (uint64_t)(0ULL - inv);
}

static void mont_mul(
    uint64_t *r,
    const uint64_t *a,
    const uint64_t *b,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    uint64_t t[MAX_LIMBS + 2];
    for (int i = 0; i <= k + 1; i++) t[i] = 0;

    for (int i = 0; i < k; i++) {
        unsigned __int128 c = 0;
        uint64_t ai = a[i];
        for (int j = 0; j < k; j++) {
            unsigned __int128 prod = (unsigned __int128)ai * b[j] + t[j] + c;
            t[j] = (uint64_t)prod;
            c = prod >> 64;
        }
        unsigned __int128 s = (unsigned __int128)t[k] + c;
        t[k] = (uint64_t)s;
        t[k + 1] = (uint64_t)(s >> 64);

        uint64_t m = t[0] * n0inv;
        unsigned __int128 p0 = (unsigned __int128)m * mod[0] + t[0];
        c = p0 >> 64;
        for (int j = 1; j < k; j++) {
            unsigned __int128 prod = (unsigned __int128)m * mod[j] + t[j] + c;
            t[j - 1] = (uint64_t)prod;
            c = prod >> 64;
        }
        unsigned __int128 s2 = (unsigned __int128)t[k] + c;
        t[k - 1] = (uint64_t)s2;
        t[k] = t[k + 1] + (uint64_t)(s2 >> 64);
        t[k + 1] = 0;
    }

    if (t[k] || limb_cmp(t, mod, k) >= 0) {
        limb_sub_raw(r, t, mod, k);
    } else {
        limb_copy(r, t, k);
    }
}

static inline void mont_sqr(
    uint64_t *r,
    const uint64_t *a,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    mont_mul(r, a, a, mod, n0inv, k);
}

static void limb_rshift1(uint64_t *a, int k) {
    for (int i = 0; i < k - 1; i++) {
        a[i] = (a[i] >> 1) | (a[i + 1] << 63);
    }
    a[k - 1] >>= 1;
}

static int check_gcd(uint64_t *out, const uint64_t *a_in, const uint64_t *mod, int k) {
    if (limb_is_zero(a_in, k)) {
        limb_copy(out, mod, k);
        return 2;
    }
    uint64_t u[MAX_LIMBS], v[MAX_LIMBS];
    limb_copy(u, a_in, k);
    limb_copy(v, mod, k);

    while ((u[0] & 1ULL) == 0ULL) limb_rshift1(u, k);

    while (!limb_is_zero(u, k)) {
        while ((u[0] & 1ULL) == 0ULL) limb_rshift1(u, k);
        int cmp = limb_cmp(u, v, k);
        if (cmp == 0) break;
        if (cmp > 0) {
            limb_sub_raw(u, u, v, k);
        } else {
            limb_sub_raw(v, v, u, k);
            while ((v[0] & 1ULL) == 0ULL) limb_rshift1(v, k);
            continue;
        }
    }
    limb_copy(out, v, k);
    if (limb_is_one(v, k)) return 0;
    if (limb_cmp(v, mod, k) == 0) return 2;
    return 1;
}

/* Odd-only sieve of Eratosthenes up to limit (half memory) */
EXPORT int32_t sieve_primes(
    uint32_t limit,
    uint8_t *is_comp_odd,
    uint32_t *primes,
    uint32_t *out_n_primes
) {
    if (limit < 2 || !is_comp_odd || !primes || !out_n_primes) return -1;
    uint32_t half = (limit + 1u) >> 1;
    for (uint32_t i = 0; i < half; i++) is_comp_odd[i] = 0;
    is_comp_odd[0] = 1; /* 1 is not prime */
    for (uint32_t i = 1; (uint64_t)(2u * i + 1u) * (2u * i + 1u) <= limit; i++) {
        if (!is_comp_odd[i]) {
            uint32_t p = 2u * i + 1u;
            uint32_t start = (p * p) >> 1;
            for (uint32_t j = start; j < half; j += p) {
                is_comp_odd[j] = 1;
            }
        }
    }
    uint32_t cnt = 0;
    primes[cnt++] = 2u;
    for (uint32_t i = 1; i < half; i++) {
        if (!is_comp_odd[i]) {
            uint32_t p = 2u * i + 1u;
            if (p <= limit) primes[cnt++] = p;
        }
    }
    *out_n_primes = cnt;
    return 0;
}

EXPORT void test_mont_mul(
    uint64_t *r,
    const uint64_t *a,
    const uint64_t *b,
    const uint64_t *mod,
    int32_t k
) {
    uint64_t n0inv = mont_n0inv(mod[0]);
    mont_mul(r, a, b, mod, n0inv, k);
}

EXPORT uint32_t trial_divide(
    const uint64_t *num,
    int32_t k,
    const uint32_t *primes,
    uint32_t n_primes
) {
    for (uint32_t idx = 0; idx < n_primes; idx++) {
        uint64_t p = primes[idx];
        uint64_t rem = 0;
        for (int i = k - 1; i >= 0; i--) {
            unsigned __int128 cur = ((unsigned __int128)rem << 64) | num[i];
            rem = (uint64_t)(cur % p);
        }
        if (rem == 0) return (uint32_t)p;
    }
    return 0;
}

EXPORT int32_t run_brent_rho(
    const uint64_t *mod,
    int32_t k,
    const uint64_t *x0_mont,
    const uint64_t *c_mont,
    const uint64_t *one_mont,
    uint32_t max_steps,
    uint64_t *out_factor
) {
    uint64_t n0inv = mont_n0inv(mod[0]);
    uint64_t y[MAX_LIMBS], x[MAX_LIMBS], ys[MAX_LIMBS], q[MAX_LIMBS], diff[MAX_LIMBS], tmp[MAX_LIMBS];
    limb_copy(y, x0_mont, k);
    limb_copy(x, x0_mont, k);
    limb_copy(q, one_mont, k);

    uint32_t r = 1;
    uint32_t m = 128;
    uint32_t steps = 0;

    while (steps < max_steps) {
        limb_copy(x, y, k);
        for (uint32_t i = 0; i < r && steps < max_steps; i++, steps++) {
            mont_sqr(tmp, y, mod, n0inv, k);
            mont_add(y, tmp, c_mont, mod, k);
        }
        uint32_t k_step = 0;
        while (k_step < r && steps < max_steps) {
            limb_copy(ys, y, k);
            uint32_t lim = r - k_step;
            if (lim > m) lim = m;
            for (uint32_t i = 0; i < lim && steps < max_steps; i++, steps++) {
                mont_sqr(tmp, y, mod, n0inv, k);
                mont_add(y, tmp, c_mont, mod, k);
                if (limb_cmp(x, y, k) >= 0) limb_sub_raw(diff, x, y, k);
                else limb_sub_raw(diff, y, x, k);
                mont_mul(tmp, q, diff, mod, n0inv, k);
                limb_copy(q, tmp, k);
            }
            int g = check_gcd(out_factor, q, mod, k);
            if (g == 1) return 1;
            if (g == 2) {
                limb_copy(y, ys, k);
                for (uint32_t i = 0; i < lim; i++) {
                    mont_sqr(tmp, y, mod, n0inv, k);
                    mont_add(y, tmp, c_mont, mod, k);
                    if (limb_cmp(x, y, k) >= 0) limb_sub_raw(diff, x, y, k);
                    else limb_sub_raw(diff, y, x, k);
                    int g2 = check_gcd(out_factor, diff, mod, k);
                    if (g2 == 1) return 1;
                    if (g2 == 2) return 0;
                }
                return 0;
            }
            k_step += lim;
        }
        r <<= 1;
    }
    return 0;
}

static void mont_pow_u64(
    uint64_t *out,
    const uint64_t *base,
    uint64_t exp,
    const uint64_t *one_mont,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    uint64_t res[MAX_LIMBS], b[MAX_LIMBS], tmp[MAX_LIMBS];
    limb_copy(res, one_mont, k);
    limb_copy(b, base, k);
    while (exp > 0) {
        if (exp & 1ULL) {
            mont_mul(tmp, res, b, mod, n0inv, k);
            limb_copy(res, tmp, k);
        }
        exp >>= 1;
        if (exp > 0) {
            mont_sqr(tmp, b, mod, n0inv, k);
            limb_copy(b, tmp, k);
        }
    }
    limb_copy(out, res, k);
}

EXPORT int32_t run_pollard_pm1(
    const uint64_t *mod,
    int32_t k,
    const uint64_t *base_mont,
    const uint64_t *one_mont,
    const uint32_t *primes,
    uint32_t n_primes,
    uint32_t B1,
    uint32_t B2,
    uint64_t *out_factor
) {
    uint64_t n0inv = mont_n0inv(mod[0]);
    uint64_t a[MAX_LIMBS], tmp[MAX_LIMBS];
    limb_copy(a, base_mont, k);

    uint32_t idx = 0;
    for (; idx < n_primes && primes[idx] <= B1; idx++) {
        uint64_t p = primes[idx];
        uint64_t pe = p;
        while (pe <= (uint64_t)B1 / p) pe *= p;
        mont_pow_u64(tmp, a, pe, one_mont, mod, n0inv, k);
        limb_copy(a, tmp, k);
    }

    mont_sub(tmp, a, one_mont, mod, k);
    int g = check_gcd(out_factor, tmp, mod, k);
    if (g == 1) return 1;
    if (g == 2) return 0;

    if (B2 <= B1 || idx >= n_primes) return 0;

    uint64_t a2[MAX_LIMBS];
    mont_sqr(a2, a, mod, n0inv, k);
    uint64_t diff_tbl[257][MAX_LIMBS];
    limb_copy(diff_tbl[0], one_mont, k);
    limb_copy(diff_tbl[1], a2, k);
    for (int d = 2; d <= 256; d++) {
        mont_mul(diff_tbl[d], diff_tbl[d - 1], a2, mod, n0inv, k);
    }

    uint32_t prev_q = primes[idx];
    uint64_t cur[MAX_LIMBS], prod[MAX_LIMBS];
    mont_pow_u64(cur, a, prev_q, one_mont, mod, n0inv, k);
    limb_copy(prod, one_mont, k);

    uint32_t batch = 0;
    for (; idx < n_primes && primes[idx] <= B2; idx++) {
        uint32_t q = primes[idx];
        if (q > prev_q) {
            uint32_t gap2 = (q - prev_q) >> 1;
            if (gap2 <= 256) {
                mont_mul(tmp, cur, diff_tbl[gap2], mod, n0inv, k);
                limb_copy(cur, tmp, k);
            } else {
                mont_pow_u64(tmp, a, q - prev_q, one_mont, mod, n0inv, k);
                mont_mul(cur, cur, tmp, mod, n0inv, k);
            }
            prev_q = q;
        }
        mont_sub(tmp, cur, one_mont, mod, k);
        mont_mul(prod, prod, tmp, mod, n0inv, k);
        batch++;
        if (batch == 8192) {
            g = check_gcd(out_factor, prod, mod, k);
            if (g == 1) return 1;
            if (g == 2) return 0;
            limb_copy(prod, one_mont, k);
            batch = 0;
        }
    }
    if (batch > 0) {
        g = check_gcd(out_factor, prod, mod, k);
        if (g == 1) return 1;
    }
    return 0;
}

static void lucas_mul(
    uint64_t *out,
    const uint64_t *v_in,
    uint64_t m,
    const uint64_t *two_mont,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    if (m == 1) {
        limb_copy(out, v_in, k);
        return;
    }
    uint64_t v0[MAX_LIMBS], v1[MAX_LIMBS], t1[MAX_LIMBS], t2[MAX_LIMBS];
    limb_copy(v0, v_in, k);
    mont_sqr(t1, v_in, mod, n0inv, k);
    mont_sub(v1, t1, two_mont, mod, k);

    int top = 63 - __builtin_clzll(m);
    for (int bit = top - 1; bit >= 0; bit--) {
        if ((m >> bit) & 1ULL) {
            mont_mul(t1, v0, v1, mod, n0inv, k);
            mont_sub(v0, t1, v_in, mod, k);
            mont_sqr(t2, v1, mod, n0inv, k);
            mont_sub(v1, t2, two_mont, mod, k);
        } else {
            mont_mul(t1, v0, v1, mod, n0inv, k);
            mont_sub(v1, t1, v_in, mod, k);
            mont_sqr(t2, v0, mod, n0inv, k);
            mont_sub(v0, t2, two_mont, mod, k);
        }
    }
    limb_copy(out, v0, k);
}

EXPORT int32_t run_williams_pp1(
    const uint64_t *mod,
    int32_t k,
    const uint64_t *v0_mont,
    const uint64_t *one_mont,
    const uint64_t *two_mont,
    const uint32_t *primes,
    uint32_t n_primes,
    uint32_t B1,
    uint32_t B2,
    uint64_t *out_factor
) {
    uint64_t n0inv = mont_n0inv(mod[0]);
    uint64_t v[MAX_LIMBS], tmp[MAX_LIMBS];
    limb_copy(v, v0_mont, k);

    uint32_t idx = 0;
    for (; idx < n_primes && primes[idx] <= B1; idx++) {
        uint64_t p = primes[idx];
        uint64_t pe = p;
        while (pe <= (uint64_t)B1 / p) pe *= p;
        lucas_mul(tmp, v, pe, two_mont, mod, n0inv, k);
        limb_copy(v, tmp, k);
    }

    mont_sub(tmp, v, two_mont, mod, k);
    int g = check_gcd(out_factor, tmp, mod, k);
    if (g == 1) return 1;
    if (g == 2) return 0;

    if (B2 <= B1 || idx >= n_primes) return 0;

    static const uint32_t R_LIST[24] = {
        1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
        53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103
    };
    uint8_t r_to_idx[105];
    for (int i = 0; i < 105; i++) r_to_idx[i] = 0;
    for (int i = 0; i < 24; i++) r_to_idx[R_LIST[i]] = (uint8_t)i;

    uint64_t baby[24][MAX_LIMBS];
    for (int i = 0; i < 24; i++) {
        lucas_mul(baby[i], v, R_LIST[i], two_mont, mod, n0inv, k);
    }

    uint64_t vD[MAX_LIMBS];
    lucas_mul(vD, v, 210ULL, two_mont, mod, n0inv, k);

    uint32_t cur_M = (primes[idx] + 105u) / 210u;
    uint64_t g_prev[MAX_LIMBS], g_curr[MAX_LIMBS], g_next[MAX_LIMBS], prod[MAX_LIMBS];
    lucas_mul(g_prev, vD, (cur_M > 1) ? (cur_M - 1u) : 1u, two_mont, mod, n0inv, k);
    lucas_mul(g_curr, vD, cur_M, two_mont, mod, n0inv, k);
    limb_copy(prod, one_mont, k);

    uint32_t batch = 0;
    for (; idx < n_primes && primes[idx] <= B2; idx++) {
        uint32_t q = primes[idx];
        uint32_t M = (q + 105u) / 210u;
        while (cur_M < M) {
            mont_mul(tmp, g_curr, vD, mod, n0inv, k);
            mont_sub(g_next, tmp, g_prev, mod, k);
            limb_copy(g_prev, g_curr, k);
            limb_copy(g_curr, g_next, k);
            cur_M++;
        }
        uint32_t baseM = 210u * M;
        uint32_t r = (q >= baseM) ? (q - baseM) : (baseM - q);
        uint8_t ri = r_to_idx[r];
        mont_sub(tmp, g_curr, baby[ri], mod, k);
        mont_mul(prod, prod, tmp, mod, n0inv, k);
        batch++;
        if (batch == 8192) {
            g = check_gcd(out_factor, prod, mod, k);
            if (g == 1) return 1;
            if (g == 2) return 0;
            limb_copy(prod, one_mont, k);
            batch = 0;
        }
    }
    if (batch > 0) {
        g = check_gcd(out_factor, prod, mod, k);
        if (g == 1) return 1;
    }
    return 0;
}

static inline void xDBL(
    Point *out,
    const Point *P,
    const uint64_t *a24,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    uint64_t sum[MAX_LIMBS], sub[MAX_LIMBS], u[MAX_LIMBS], v[MAX_LIMBS], diff[MAX_LIMBS], t1[MAX_LIMBS], t2[MAX_LIMBS];
    mont_add(sum, P->x, P->z, mod, k);
    mont_sub(sub, P->x, P->z, mod, k);
    mont_sqr(u, sum, mod, n0inv, k);
    mont_sqr(v, sub, mod, n0inv, k);
    mont_sub(diff, u, v, mod, k);
    mont_mul(out->x, u, v, mod, n0inv, k);
    mont_mul(t1, a24, diff, mod, n0inv, k);
    mont_add(t2, v, t1, mod, k);
    mont_mul(out->z, diff, t2, mod, n0inv, k);
}

static inline void xADD(
    Point *out,
    const Point *P,
    const Point *Q,
    const Point *Diff,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    uint64_t a[MAX_LIMBS], b[MAX_LIMBS], c[MAX_LIMBS], d[MAX_LIMBS];
    uint64_t u[MAX_LIMBS], v[MAX_LIMBS], add[MAX_LIMBS], sub[MAX_LIMBS];
    uint64_t add2[MAX_LIMBS], sub2[MAX_LIMBS];
    mont_sub(a, P->x, P->z, mod, k);
    mont_add(b, Q->x, Q->z, mod, k);
    mont_add(c, P->x, P->z, mod, k);
    mont_sub(d, Q->x, Q->z, mod, k);
    mont_mul(u, a, b, mod, n0inv, k);
    mont_mul(v, c, d, mod, n0inv, k);
    mont_add(add, u, v, mod, k);
    mont_sub(sub, u, v, mod, k);
    mont_sqr(add2, add, mod, n0inv, k);
    mont_sqr(sub2, sub, mod, n0inv, k);
    mont_mul(out->x, Diff->z, add2, mod, n0inv, k);
    mont_mul(out->z, Diff->x, sub2, mod, n0inv, k);
}

static void xMUL(
    Point *out,
    uint64_t scalar,
    const Point *P,
    const uint64_t *a24,
    const uint64_t *mod,
    uint64_t n0inv,
    int k
) {
    if (scalar == 1ULL) {
        *out = *P;
        return;
    }
    Point R0, R1, T0, T1;
    R0 = *P;
    xDBL(&R1, P, a24, mod, n0inv, k);

    int top = 63 - __builtin_clzll(scalar);
    for (int bit = top - 1; bit >= 0; bit--) {
        if ((scalar >> bit) & 1ULL) {
            xADD(&T0, &R0, &R1, P, mod, n0inv, k);
            xDBL(&T1, &R1, a24, mod, n0inv, k);
            R0 = T0;
            R1 = T1;
        } else {
            xADD(&T1, &R0, &R1, P, mod, n0inv, k);
            xDBL(&T0, &R0, a24, mod, n0inv, k);
            R0 = T0;
            R1 = T1;
        }
    }
    *out = R0;
}

/* Single Montgomery ECM curve: Stage 1 up to B1, Stage 2 (D=2310 BSGS) up to B2.
   Returns 1 if non-trivial factor written to out_factor, 0 otherwise. */
EXPORT int32_t run_ecm_curve(
    const uint64_t *mod,
    int32_t k,
    const uint64_t *x1_mont,
    const uint64_t *z1_mont,
    const uint64_t *a24_mont,
    const uint64_t *one_mont,
    const uint32_t *primes,
    uint32_t n_primes,
    uint32_t B1,
    uint32_t B2,
    uint64_t *out_factor
) {
    uint64_t n0inv = mont_n0inv(mod[0]);
    Point Q, Tmp;
    limb_copy(Q.x, x1_mont, k);
    limb_copy(Q.z, z1_mont, k);

    /* Stage 1 */
    uint32_t idx = 0;
    for (; idx < n_primes && primes[idx] <= B1; idx++) {
        uint64_t p = primes[idx];
        uint64_t pe = p;
        while (pe <= (uint64_t)B1 / p) pe *= p;
        xMUL(&Tmp, pe, &Q, a24_mont, mod, n0inv, k);
        Q = Tmp;
    }

    int g = check_gcd(out_factor, Q.z, mod, k);
    if (g == 1) return 1;
    if (g == 2) return 0;

    if (B2 <= B1 || idx >= n_primes) return 0;

    /* Stage 2: D = 2310 = 2*3*5*7*11 BSGS (240 baby steps) */
    uint32_t R_LIST[240];
    uint8_t r_to_idx[1156];
    int n_r = 0;
    for (uint32_t r = 1; r <= 1154u; r++) {
        if (r % 2u != 0u && r % 3u != 0u && r % 5u != 0u && r % 7u != 0u && r % 11u != 0u) {
            r_to_idx[r] = (uint8_t)n_r;
            R_LIST[n_r++] = r;
        }
    }

    Point baby[240];
    uint64_t prod[MAX_LIMBS], t1[MAX_LIMBS], t2[MAX_LIMBS], diff[MAX_LIMBS];
    limb_copy(prod, one_mont, k);

    for (int i = 0; i < n_r; i++) {
        xMUL(&baby[i], R_LIST[i], &Q, a24_mont, mod, n0inv, k);
        mont_mul(prod, prod, baby[i].z, mod, n0inv, k);
    }
    g = check_gcd(out_factor, prod, mod, k);
    if (g == 1) return 1;
    if (g == 2) return 0;

    Point step, g_prev, g_curr, g_next;
    xMUL(&step, 2310ULL, &Q, a24_mont, mod, n0inv, k);
    uint32_t cur_M = (primes[idx] + 1155u) / 2310u;
    if (cur_M < 2u) cur_M = 2u;
    xMUL(&g_prev, cur_M - 1u, &step, a24_mont, mod, n0inv, k);
    xMUL(&g_curr, cur_M, &step, a24_mont, mod, n0inv, k);

    limb_copy(prod, one_mont, k);
    uint32_t batch = 0;
    for (; idx < n_primes && primes[idx] <= B2; idx++) {
        uint32_t q = primes[idx];
        uint32_t M = (q + 1155u) / 2310u;
        if (M < cur_M) continue;
        while (cur_M < M) {
            xADD(&g_next, &g_curr, &step, &g_prev, mod, n0inv, k);
            g_prev = g_curr;
            g_curr = g_next;
            cur_M++;
        }
        uint32_t baseM = 2310u * M;
        uint32_t r = (q >= baseM) ? (q - baseM) : (baseM - q);
        uint8_t ri = r_to_idx[r];
        mont_mul(t1, g_curr.x, baby[ri].z, mod, n0inv, k);
        mont_mul(t2, g_curr.z, baby[ri].x, mod, n0inv, k);
        mont_sub(diff, t1, t2, mod, k);
        mont_mul(prod, prod, diff, mod, n0inv, k);
        batch++;
        if (batch == 8192u) {
            g = check_gcd(out_factor, prod, mod, k);
            if (g == 1) return 1;
            if (g == 2) return 0;
            limb_copy(prod, one_mont, k);
            batch = 0;
        }
    }
    if (batch > 0) {
        g = check_gcd(out_factor, prod, mod, k);
        if (g == 1) return 1;
    }
    return 0;
}
"""


def compile_ecm_dll() -> Path:
    tmp_dir = Path(tempfile.gettempdir())
    c_path = tmp_dir / "ecm_mont_crack_v2.c"
    lib_path = tmp_dir / ("ecm_mont_crack_v2.dll" if os.name == "nt" else "ecm_mont_crack_v2.so")
    c_path.write_text(C_SOURCE, encoding="utf-8")

    if os.name == "nt":
        home = Path.home()
        tc_candidates = [
            home / ".lean4" / "toolchain" / "lean-4.36.0-windows",
            home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0",
        ]
        clang_exe = None
        tc_dir = None
        for tc in tc_candidates:
            c = tc / "bin" / "clang.exe"
            if c.exists():
                clang_exe = c
                tc_dir = tc
                break
        if clang_exe is not None and tc_dir is not None:
            cmd = [
                str(clang_exe), "-std=c11", "-O3", "-march=native", "-shared",
                f"-I{tc_dir / 'include' / 'clang'}",
                f"-L{tc_dir / 'lib'}",
                str(c_path), "-o", str(lib_path),
            ]
        else:
            cc = shutil.which("clang") or shutil.which("gcc")
            if not cc:
                raise RuntimeError("No C compiler found")
            cmd = [cc, "-std=c11", "-O3", "-march=native", "-shared", str(c_path), "-o", str(lib_path)]
    else:
        cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
        if not cc:
            raise RuntimeError("No C compiler found")
        cmd = [cc, "-std=c11", "-O3", "-march=native", "-fPIC", "-shared", str(c_path), "-o", str(lib_path)]

    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Compilation failed:\n{proc.stdout}\n{proc.stderr}")
    return lib_path


def load_lib(lib_path: Path) -> ctypes.CDLL:
    lib = ctypes.CDLL(str(lib_path))
    u64p = ctypes.POINTER(ctypes.c_uint64)
    u32p = ctypes.POINTER(ctypes.c_uint32)
    u8p = ctypes.POINTER(ctypes.c_uint8)

    lib.sieve_primes.argtypes = [ctypes.c_uint32, u8p, u32p, u32p]
    lib.sieve_primes.restype = ctypes.c_int32
    lib.test_mont_mul.argtypes = [u64p, u64p, u64p, u64p, ctypes.c_int32]
    lib.test_mont_mul.restype = None
    lib.trial_divide.argtypes = [u64p, ctypes.c_int32, u32p, ctypes.c_uint32]
    lib.trial_divide.restype = ctypes.c_uint32
    lib.run_brent_rho.argtypes = [u64p, ctypes.c_int32, u64p, u64p, u64p, ctypes.c_uint32, u64p]
    lib.run_brent_rho.restype = ctypes.c_int32
    lib.run_pollard_pm1.argtypes = [u64p, ctypes.c_int32, u64p, u64p, u32p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, u64p]
    lib.run_pollard_pm1.restype = ctypes.c_int32
    lib.run_williams_pp1.argtypes = [u64p, ctypes.c_int32, u64p, u64p, u64p, u32p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, u64p]
    lib.run_williams_pp1.restype = ctypes.c_int32
    lib.run_ecm_curve.argtypes = [u64p, ctypes.c_int32, u64p, u64p, u64p, u64p, u32p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, u64p]
    lib.run_ecm_curve.restype = ctypes.c_int32
    return lib


def build_shared_primes_file(lib: ctypes.CDLL, limit: int = 100_000_000) -> tuple[Path, int]:
    tmp_path = Path(tempfile.gettempdir()) / f"primes_{limit}.bin"
    half = (limit + 1) // 2
    max_pi = int(1.15 * limit / math.log(limit)) + 16384
    is_comp = (ctypes.c_uint8 * half)()
    primes_arr = (ctypes.c_uint32 * max_pi)()
    n_primes_c = ctypes.c_uint32(0)
    rc = lib.sieve_primes(limit, is_comp, primes_arr, ctypes.byref(n_primes_c))
    assert rc == 0
    n_primes = n_primes_c.value
    raw = ctypes.string_at(primes_arr, n_primes * 4)
    tmp_path.write_bytes(raw)
    return tmp_path, n_primes


def load_primes_from_file(path: Path, n_primes: int):
    raw = path.read_bytes()
    assert len(raw) == n_primes * 4
    arr = (ctypes.c_uint32 * n_primes).from_buffer_copy(raw)
    return arr


def int_to_limbs(val: int, k: int):
    arr = (ctypes.c_uint64 * 16)()
    mask = (1 << 64) - 1
    for i in range(k):
        arr[i] = val & mask
        val >>= 64
    return arr


def limbs_to_int(arr, k: int) -> int:
    val = 0
    for i in range(k - 1, -1, -1):
        val = (val << 64) | int(arr[i])
    return val


def exact_kth_root_check(F: int) -> tuple[bool, str]:
    v2 = 0
    t = F
    while (t & 1) == 0:
        t >>= 1
        v2 += 1
    v3 = 0
    t = F
    while t % 3 == 0:
        t //= 3
        v3 += 1

    max_k = F.bit_length()
    for k in range(2, max_k + 1):
        if k == 2:
            r = math.isqrt(F)
            if r * r == F:
                return True, f"square: {r}^2"
        else:
            lo = 1 << ((F.bit_length() - 1) // k)
            hi = 1 << ((F.bit_length() + k - 1) // k)
            while lo < hi:
                mid = (lo + hi + 1) >> 1
                if pow(mid, k) <= F:
                    lo = mid
                else:
                    hi = mid - 1
            if pow(lo, k) == F:
                return True, f"{k}-th power: {lo}^{k}"
    return False, f"not perfect power (v2={v2}, v3={v3}, exact roots checked 2..{max_k})"


def deterministic_mr_u64(n: int) -> bool:
    if n < 2:
        return False
    bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_verified_prime(p: int) -> bool:
    if p < (1 << 64):
        return deterministic_mr_u64(p) and bool(sympy.isprime(p))
    return bool(sympy.isprime(p))


def extract_witness_from_factor(F: int, M: int, d: int) -> int | None:
    candidates = sorted([d, M // d])
    for c in candidates:
        if c <= 1:
            continue
        if is_verified_prime(c):
            if F % c == 0 and F % (c * c) != 0:
                return c
        elif c.bit_length() <= 115:
            fac = sympy.factorint(c)
            for p in sorted(fac.keys()):
                if is_verified_prime(p) and F % p == 0 and F % (p * p) != 0:
                    return p
    return None


def self_test_c_engine(lib: ctypes.CDLL, primes_arr, n_primes: int) -> None:
    rng = random.Random(20261208)
    for bits in (159, 327, 507, 819):
        k = (bits + 63) // 64
        R = 1 << (64 * k)
        N = rng.getrandbits(bits) | 1 | (1 << (bits - 1))
        a = rng.randrange(1, N)
        b = rng.randrange(1, N)
        out = (ctypes.c_uint64 * 16)()
        lib.test_mont_mul(out, int_to_limbs((a * R) % N, k), int_to_limbs((b * R) % N, k), int_to_limbs(N, k), k)
        assert limbs_to_int(out, k) == (a * b * R) % N

    # Test D=2310 ECM on a 170-bit semiprime with a 13-digit factor
    p1 = int(sympy.nextprime(10**12 + 98765))
    p2 = int(sympy.nextprime(10**38 + 43211))
    N = p1 * p2
    k = (N.bit_length() + 63) // 64
    R = 1 << (64 * k)
    found = None
    for sigma in range(6, 80):
        u = (sigma * sigma - 5) % N
        v = (4 * sigma) % N
        x1 = pow(u, 3, N)
        z1 = pow(v, 3, N)
        denom = (16 * x1 * v) % N
        g = math.gcd(denom, N)
        if 1 < g < N:
            found = g
            break
        num = (pow(v - u, 3, N) * (3 * u + v)) % N
        a24 = (num * pow(denom, -1, N)) % N
        out = (ctypes.c_uint64 * 16)()
        rc = lib.run_ecm_curve(
            int_to_limbs(N, k), k,
            int_to_limbs((x1 * R) % N, k),
            int_to_limbs((z1 * R) % N, k),
            int_to_limbs((a24 * R) % N, k),
            int_to_limbs(R % N, k),
            primes_arr, n_primes, 10_000, 500_000, out
        )
        if rc == 1:
            found = math.gcd(limbs_to_int(out, k), N)
            if 1 < found < N:
                break
    assert found in (p1, p2), f"D=2310 ECM self-test failed! found={found}"


def get_F_and_M(n3: int) -> tuple[int, int]:
    F = math.factorial(6) + math.factorial(9) + math.factorial(n3)
    A = 505 + math.prod(range(7, n3 + 1))
    assert F == 720 * A
    M = A
    for small_p in (5, 101):
        while M % small_p == 0:
            M //= small_p
    return F, M


def sprint_worker(
    worker_id: int,
    targets: list[int],
    lib_path_str: str,
    primes_path_str: str,
    n_primes: int,
    deadline_ts: float,
    cracked_flags,
    out_queue,
) -> dict:
    """
    One of 24 parallel workers for the strict 300s sprint on SPRINT_4_TARGETS.
    Dynamically reassigns to remaining unsolved targets as soon as any target is cracked.
    """
    lib = load_lib(Path(lib_path_str))
    primes_arr = load_primes_from_file(Path(primes_path_str), n_primes)
    out_l = (ctypes.c_uint64 * 16)()

    # Precompute F, M, and Montgomery contexts for all 4 targets
    ctx = {}
    for idx_t, n3 in enumerate(targets):
        F, M = get_F_and_M(n3)
        k = (M.bit_length() + 63) // 64
        R = 1 << (64 * k)
        ctx[idx_t] = {
            "n3": n3, "F": F, "M": M, "k": k, "R": R,
            "mod_l": int_to_limbs(M, k),
            "one_m": int_to_limbs(R % M, k),
            "two_m": int_to_limbs((2 * R) % M, k),
        }

    # Choose ECM parameter profile by worker lane (6 workers per target across 4 targets)
    lane = worker_id // len(targets)  # 0..5
    # lane 0: P-1(3e6, 1e8) + P+1(1.5e6, 4e7) + ECM(2e6, 1e8)
    # lane 1, 2: ECM(1e6, 5e7)  (high curve throughput)
    # lane 3, 4: ECM(2e6, 1e8)  (deep curves)
    # lane 5:    ECM(3e6, 1e8)  (extra-deep curves)
    lane_profiles = [
        (2_000_000, 100_000_000),
        (1_000_000, 50_000_000),
        (1_000_000, 50_000_000),
        (2_000_000, 100_000_000),
        (2_000_000, 100_000_000),
        (3_000_000, 100_000_000),
    ]
    B1, B2 = lane_profiles[lane % len(lane_profiles)]

    cur_idx = worker_id % len(targets)
    rng = random.Random(2026120800 + worker_id * 10007)
    stats = {n3: {"curves": 0, "max_B1": 0, "max_B2": 0, "pm1_done": False, "pp1_done": False} for n3 in targets}

    def pick_target(preferred: int) -> int | None:
        if cracked_flags[preferred] == 0:
            return preferred
        for offset in range(1, len(targets)):
            cand = (preferred + offset) % len(targets)
            if cracked_flags[cand] == 0:
                return cand
        return None

    def handle_factor(idx_t: int, d: int, method: str) -> bool:
        c = ctx[idx_t]
        d = math.gcd(d, c["M"])
        if d <= 1 or d >= c["M"]:
            return False
        w = extract_witness_from_factor(c["F"], c["M"], d)
        if w is not None:
            cracked_flags[idx_t] = 1
            out_queue.put({
                "n3": c["n3"],
                "cofactor_bits": c["M"].bit_length(),
                "witness_p": w,
                "method": method,
                "worker_id": worker_id,
                "ts": time.time(),
            })
            return True
        return False

    # Lane 0 runs deep trial division (<=1e8) + Pollard p-1 (3e6, 1e8) + Williams p+1 (1.5e6, 4e7) first
    if lane == 0 and cracked_flags[cur_idx] == 0 and time.time() < deadline_ts:
        c = ctx[cur_idx]
        n3 = c["n3"]
        td_p = lib.trial_divide(c["mod_l"], c["k"], primes_arr, n_primes)
        if td_p > 0 and handle_factor(cur_idx, int(td_p), "trial_div(<=1e8)"):
            pass
        if cracked_flags[cur_idx] == 0 and time.time() < deadline_ts:
            rc = lib.run_pollard_pm1(
                c["mod_l"], c["k"], c["two_m"], c["one_m"], primes_arr, n_primes, 3_000_000, 100_000_000, out_l
            )
            stats[n3]["pm1_done"] = True
            if rc == 1:
                handle_factor(cur_idx, limbs_to_int(out_l, c["k"]), "pollard_pm1(3e6,1e8)")
        for v_seed in (5, 7):
            if cracked_flags[cur_idx] != 0 or time.time() >= deadline_ts:
                break
            rc = lib.run_williams_pp1(
                c["mod_l"], c["k"], int_to_limbs((v_seed * c["R"]) % c["M"], c["k"]),
                c["one_m"], c["two_m"], primes_arr, n_primes, 1_500_000, 40_000_000, out_l
            )
            stats[n3]["pp1_done"] = True
            if rc == 1:
                handle_factor(cur_idx, limbs_to_int(out_l, c["k"]), f"williams_pp1(v={v_seed},1.5e6,4e7)")

    # Main ECM loop until deadline or all 4 cracked
    while time.time() < deadline_ts:
        tgt = pick_target(cur_idx)
        if tgt is None:
            break
        cur_idx = tgt
        c = ctx[cur_idx]
        M = c["M"]
        k = c["k"]
        R = c["R"]
        n3 = c["n3"]

        # Guard against overshooting 300s hard cap on the slow 819-bit curve
        rem = deadline_ts - time.time()
        curve_B1, curve_B2 = B1, B2
        if n3 == 146 and rem < 18.0:
            if rem < 4.0:
                break
            curve_B1, curve_B2 = 500_000, 20_000_000
        elif rem < 8.0:
            if rem < 2.0:
                break
            curve_B1, curve_B2 = 500_000, 20_000_000

        sigma = rng.randrange(6, 10**12)
        u = (sigma * sigma - 5) % M
        v = (4 * sigma) % M
        x1 = pow(u, 3, M)
        z1 = pow(v, 3, M)
        denom = (16 * x1 * v) % M
        g = math.gcd(denom, M)
        if 1 < g < M:
            handle_factor(cur_idx, g, f"ecm_init(B1={curve_B1},w={worker_id})")
            continue
        if g == M:
            continue
        num = (pow(v - u, 3, M) * (3 * u + v)) % M
        a24 = (num * pow(denom, -1, M)) % M

        rc = lib.run_ecm_curve(
            c["mod_l"], k,
            int_to_limbs((x1 * R) % M, k),
            int_to_limbs((z1 * R) % M, k),
            int_to_limbs((a24 * R) % M, k),
            c["one_m"],
            primes_arr, n_primes, curve_B1, curve_B2, out_l
        )
        stats[n3]["curves"] += 1
        stats[n3]["max_B1"] = max(stats[n3]["max_B1"], curve_B1)
        stats[n3]["max_B2"] = max(stats[n3]["max_B2"], curve_B2)
        if rc == 1:
            handle_factor(
                cur_idx,
                limbs_to_int(out_l, k),
                f"ecm_D2310(B1={curve_B1},B2={curve_B2},w={worker_id},sigma={sigma})"
            )

    return stats


def run_sprint(budget_sec: float, n_workers: int, out_json: Path | None) -> None:
    t_wall0 = time.perf_counter()
    print(f"[1/4] Verifying all 4 sprint targets {SPRINT_4_TARGETS} are not perfect powers (k >= 2)...")
    for n3 in SPRINT_4_TARGETS:
        F, M = get_F_and_M(n3)
        is_pp, detail = exact_kth_root_check(F)
        assert not is_pp
        print(f"      n3={n3:3d}: cofactor={M.bit_length():3d} bits (~{len(str(M)):3d} digits), {detail}")

    t1 = time.perf_counter()
    lib_path = compile_ecm_dll()
    lib = load_lib(lib_path)
    primes_path, n_primes = build_shared_primes_file(lib, limit=100_000_000)
    primes_arr = load_primes_from_file(primes_path, n_primes)
    self_test_c_engine(lib, primes_arr, n_primes)
    del primes_arr
    print(f"[2/4] Compiled D=2310 C Montgomery ECM DLL & sieved {n_primes:,} primes <= 1e8 -> {primes_path.name} in {time.perf_counter() - t1:.2f}s", flush=True)

    # Strict wall-clock budget (leave 5s margin so total sprint stays strictly <= budget_sec)
    sprint_t0 = time.time()
    deadline_ts = sprint_t0 + max(10.0, budget_sec - 5.0)
    print(f"[3/4] Launching {n_workers}-core concentrated sprint on {SPRINT_4_TARGETS} (hard wall cap = {budget_sec:.0f}s)...", flush=True)

    mgr = multiprocessing.Manager()
    cracked_flags = mgr.list([0] * len(SPRINT_4_TARGETS))
    out_queue = mgr.Queue()

    found_map: dict[int, dict] = {}
    agg_stats = {n3: {"curves": 0, "max_B1": 0, "max_B2": 0, "pm1_done": False, "pp1_done": False} for n3 in SPRINT_4_TARGETS}

    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
        futs = [
            ex.submit(
                sprint_worker, w, SPRINT_4_TARGETS, str(lib_path), str(primes_path),
                n_primes, deadline_ts, cracked_flags, out_queue
            )
            for w in range(n_workers)
        ]
        # Monitor queue live while workers run
        while True:
            while not out_queue.empty():
                item = out_queue.get()
                n3 = item["n3"]
                if n3 not in found_map:
                    F, _ = get_F_and_M(n3)
                    p = item["witness_p"]
                    assert F % p == 0 and F % (p * p) != 0 and is_verified_prime(p)
                    item["elapsed_sec"] = round(item["ts"] - sprint_t0, 2)
                    item["verified"] = True
                    found_map[n3] = item
                    print(f"      [CRACKED!] n3={n3:3d} ({item['cofactor_bits']} bits) -> p = {p} "
                          f"({len(str(p))} digits) via {item['method']} at t={item['elapsed_sec']}s", flush=True)
            if all(f.done() for f in futs):
                break
            time.sleep(0.5)

        for f in futs:
            st = f.result()
            for n3 in SPRINT_4_TARGETS:
                agg_stats[n3]["curves"] += st[n3]["curves"]
                agg_stats[n3]["max_B1"] = max(agg_stats[n3]["max_B1"], st[n3]["max_B1"])
                agg_stats[n3]["max_B2"] = max(agg_stats[n3]["max_B2"], st[n3]["max_B2"])
                agg_stats[n3]["pm1_done"] = agg_stats[n3]["pm1_done"] or st[n3]["pm1_done"]
                agg_stats[n3]["pp1_done"] = agg_stats[n3]["pp1_done"] or st[n3]["pp1_done"]

    # Drain any final items
    while not out_queue.empty():
        item = out_queue.get()
        n3 = item["n3"]
        if n3 not in found_map:
            F, _ = get_F_and_M(n3)
            p = item["witness_p"]
            assert F % p == 0 and F % (p * p) != 0 and is_verified_prime(p)
            item["elapsed_sec"] = round(item["ts"] - sprint_t0, 2)
            item["verified"] = True
            found_map[n3] = item

    sprint_wall = time.time() - sprint_t0
    total_wall = time.perf_counter() - t_wall0

    print(f"\n[4/4] Independent Final Verification (sprint wall = {sprint_wall:.2f}s, total = {total_wall:.2f}s)")
    print("=" * 112)
    print(f"{'n3':>4} | {'bits':>5} | {'witness_prime_p':>34} | {'verified':>12} | {'curves':>6} | {'max(B1,B2)':>18} | status/method")
    print("-" * 112)
    for n3 in SPRINT_4_TARGETS:
        F, M = get_F_and_M(n3)
        st = agg_stats[n3]
        bstr = f"({st['max_B1']//1000}k,{st['max_B2']//1000000}M)"
        if n3 in found_map:
            item = found_map[n3]
            p = item["witness_p"]
            assert is_verified_prime(p) and F % p == 0 and F % (p * p) != 0
            print(f"{n3:4d} | {M.bit_length():5d} | {p:>34d} | {'PASS (exact)':>12} | {st['curves']:6d} | {bstr:>18} | {item['method']}")
        else:
            print(f"{n3:4d} | {M.bit_length():5d} | {'UNSOLVED':>34} | {'-':>12} | {st['curves']:6d} | {bstr:>18} | td<=1e8, p-1(3e6,1e8), p+1(1.5e6,4e7)")
    print("=" * 112)
    print(f"SPRINT RESULT: Cracked {len(found_map)} / {len(SPRINT_4_TARGETS)} remaining targets "
          f"(overall {8 + len(found_map)} / 12 of hard (6,9,n3) targets, {188 + len(found_map)} / 192 total).")

    if out_json is not None:
        payload = {
            "sprint_wall_sec": round(sprint_wall, 3),
            "n_workers": n_workers,
            "targets": SPRINT_4_TARGETS,
            "cracked_in_sprint": {
                str(n3): {
                    "cofactor_bits": found_map[n3]["cofactor_bits"],
                    "witness_prime_p": str(found_map[n3]["witness_p"]),
                    "witness_digits": len(str(found_map[n3]["witness_p"])),
                    "method": found_map[n3]["method"],
                    "elapsed_sec": found_map[n3]["elapsed_sec"],
                    "verified": True,
                }
                for n3 in SPRINT_4_TARGETS if n3 in found_map
            },
            "unsolved_after_sprint": {
                str(n3): {
                    "cofactor_bits": get_F_and_M(n3)[1].bit_length(),
                    "cofactor_digits": len(str(get_F_and_M(n3)[1])),
                    "perfect_power": False,
                    "ecm_curves_run": agg_stats[n3]["curves"],
                    "max_B1": agg_stats[n3]["max_B1"],
                    "max_B2": agg_stats[n3]["max_B2"],
                    "trial_div_bound": 100_000_000,
                    "pollard_pm1_bounds": [3_000_000, 100_000_000],
                    "williams_pp1_bounds": [1_500_000, 40_000_000],
                }
                for n3 in SPRINT_4_TARGETS if n3 not in found_map
            },
            "stats": {str(k): v for k, v in agg_stats.items()},
        }
        out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"Wrote sprint report -> {out_json}")


def flint_siqs_worker(n3: int, out_queue, n_threads: int) -> None:
    """Run FLINT multi-threaded C SIQS/ECM on M(n3) in an isolated killable process."""
    import flint
    t0 = time.time()
    flint.ctx.threads = n_threads
    F, M = get_F_and_M(n3)
    fac = flint.fmpz(M).factor()
    # Extract smallest single prime factor p || F
    for p_fmpz, _ in fac:
        p = int(p_fmpz)
        if p > 1 and is_verified_prime(p) and F % p == 0 and F % (p * p) != 0:
            out_queue.put({
                "n3": n3,
                "cofactor_bits": M.bit_length(),
                "witness_p": p,
                "method": f"flint_siqs(threads={n_threads})",
                "elapsed_sec": round(time.time() - t0, 2),
                "full_factorization": [(str(int(q)), int(e)) for q, e in fac],
            })
            return


def deep_ecm_worker(
    worker_id: int,
    n3: int,
    lib_path_str: str,
    primes_path_str: str,
    n_primes: int,
    deadline_ts: float,
    stop_event,
    out_queue,
    curve_counter,
) -> dict:
    """High-B1 (3M..11M) C Montgomery D=2310 ECM worker for a single target n3."""
    lib = load_lib(Path(lib_path_str))
    primes_arr = load_primes_from_file(Path(primes_path_str), n_primes)
    out_l = (ctypes.c_uint64 * 16)()

    F, M = get_F_and_M(n3)
    k = (M.bit_length() + 63) // 64
    R = 1 << (64 * k)
    mod_l = int_to_limbs(M, k)
    one_m = int_to_limbs(R % M, k)

    # Tiered deep ECM profiles: B1 in [3M, 5M, 8M, 11M], B2 in [100M, 150M, 200M]
    profiles = [
        (3_000_000, 100_000_000),
        (5_000_000, 150_000_000),
        (8_000_000, 200_000_000),
        (11_000_000, 200_000_000),
    ]
    B1, B2 = profiles[worker_id % len(profiles)]
    rng = random.Random(2026120899 + n3 * 100003 + worker_id * 7919)
    t0 = time.time()
    curves = 0
    max_b1 = 0
    max_b2 = 0

    while not stop_event.is_set() and time.time() < deadline_ts:
        rem = deadline_ts - time.time()
        c_b1, c_b2 = B1, B2
        if rem < 25.0:
            if rem < 5.0:
                break
            c_b1, c_b2 = 3_000_000, 100_000_000

        sigma = rng.randrange(6, 10**14)
        u = (sigma * sigma - 5) % M
        v = (4 * sigma) % M
        x1 = pow(u, 3, M)
        z1 = pow(v, 3, M)
        denom = (16 * x1 * v) % M
        g = math.gcd(denom, M)
        if 1 < g < M:
            w = extract_witness_from_factor(F, M, g)
            if w is not None:
                stop_event.set()
                out_queue.put({
                    "n3": n3, "cofactor_bits": M.bit_length(), "witness_p": w,
                    "method": f"ecm_init(B1={c_b1},w={worker_id})",
                    "elapsed_sec": round(time.time() - t0, 2),
                })
                break
            continue
        if g == M:
            continue
        num = (pow(v - u, 3, M) * (3 * u + v)) % M
        a24 = (num * pow(denom, -1, M)) % M

        rc = lib.run_ecm_curve(
            mod_l, k,
            int_to_limbs((x1 * R) % M, k),
            int_to_limbs((z1 * R) % M, k),
            int_to_limbs((a24 * R) % M, k),
            one_m,
            primes_arr, n_primes, c_b1, c_b2, out_l
        )
        curves += 1
        max_b1 = max(max_b1, c_b1)
        max_b2 = max(max_b2, c_b2)
        with curve_counter.get_lock():
            curve_counter.value += 1

        if rc == 1:
            d = math.gcd(limbs_to_int(out_l, k), M)
            if 1 < d < M:
                w = extract_witness_from_factor(F, M, d)
                if w is not None:
                    stop_event.set()
                    out_queue.put({
                        "n3": n3,
                        "cofactor_bits": M.bit_length(),
                        "witness_p": w,
                        "method": f"ecm_D2310(B1={c_b1},B2={c_b2},w={worker_id},sigma={sigma})",
                        "elapsed_sec": round(time.time() - t0, 2),
                    })
                    break

    return {"curves": curves, "max_B1": max_b1, "max_B2": max_b2}


def run_deep_phase(
    n3: int,
    lib_path: Path,
    primes_path: Path,
    n_primes: int,
    phase_deadline_ts: float,
    use_flint_threads: int,
    n_ecm_workers: int,
) -> dict:
    """Run one deep factoring phase on target n3 (optional FLINT SIQS + parallel C ECM)."""
    t0 = time.time()
    ctx_mp = multiprocessing.get_context("spawn")
    stop_event = ctx_mp.Event()
    out_queue = ctx_mp.Queue()
    curve_counter = ctx_mp.Value("i", 0)

    flint_proc = None
    if use_flint_threads > 0:
        flint_proc = ctx_mp.Process(target=flint_siqs_worker, args=(n3, out_queue, use_flint_threads))
        flint_proc.start()

    ecm_procs = []
    for wid in range(n_ecm_workers):
        p = ctx_mp.Process(
            target=deep_ecm_worker,
            args=(wid, n3, str(lib_path), str(primes_path), n_primes, phase_deadline_ts, stop_event, out_queue, curve_counter),
        )
        p.start()
        ecm_procs.append(p)

    found = None
    last_log = t0
    try:
        while time.time() < phase_deadline_ts:
            try:
                item = out_queue.get(timeout=1.0)
                if item is not None and item.get("n3") == n3:
                    F, _ = get_F_and_M(n3)
                    wp = item["witness_p"]
                    assert is_verified_prime(wp) and F % wp == 0 and F % (wp * wp) != 0
                    found = item
                    stop_event.set()
                    print(f"      [CRACKED!] n3={n3} -> p = {wp} ({len(str(wp))} digits) "
                          f"via {item['method']} in {time.time() - t0:.2f}s (ECM curves={curve_counter.value})", flush=True)
                    break
            except Exception:
                pass

            if flint_proc is not None and not flint_proc.is_alive() and all(not p.is_alive() for p in ecm_procs):
                break
            if flint_proc is None and all(not p.is_alive() for p in ecm_procs):
                break

            now = time.time()
            if now - last_log >= 60.0:
                print(f"      [progress] n3={n3}: elapsed={now - t0:.0f}s, ECM curves={curve_counter.value}, "
                      f"FLINT alive={flint_proc.is_alive() if flint_proc else False}", flush=True)
                last_log = now
    finally:
        stop_event.set()
        if flint_proc is not None and flint_proc.is_alive():
            flint_proc.terminate()
            flint_proc.join(timeout=5.0)
            if flint_proc.is_alive():
                flint_proc.kill()
        for p in ecm_procs:
            p.join(timeout=15.0)
            if p.is_alive():
                p.terminate()
                p.join(timeout=3.0)
        # Drain queue in case a worker found a factor right at shutdown
        while found is None:
            try:
                item = out_queue.get_nowait()
                if item is not None and item.get("n3") == n3:
                    F, _ = get_F_and_M(n3)
                    wp = item["witness_p"]
                    if is_verified_prime(wp) and F % wp == 0 and F % (wp * wp) != 0:
                        found = item
            except Exception:
                break

    elapsed = time.time() - t0
    _, M = get_F_and_M(n3)
    return {
        "n3": n3,
        "cofactor_bits": M.bit_length(),
        "cofactor_digits": len(str(M)),
        "found": found,
        "ecm_curves": int(curve_counter.value),
        "elapsed_sec": round(elapsed, 2),
        "flint_threads": use_flint_threads,
        "ecm_workers": n_ecm_workers,
    }


def run_deep_sprint(total_budget_sec: float, phase1_max_sec: float, out_json: Path | None) -> None:
    """
    45-minute (2700s) hard-capped deep sprint prioritizing n3=74 (346-bit, FLINT 18-thread SIQS + 10-core ECM),
    then giving all remaining time to n3=84 (409-bit, 24-core deep ECM B1=3M..11M, B2=100M..200M).
    """
    t_wall0 = time.time()
    hard_deadline = t_wall0 + max(30.0, total_budget_sec - 20.0)

    print(f"[1/4] Preparing C Montgomery D=2310 ECM DLL & prime table <= 200,000,000...", flush=True)
    t1 = time.perf_counter()
    lib_path = compile_ecm_dll()
    lib = load_lib(lib_path)
    primes_path, n_primes = build_shared_primes_file(lib, limit=200_000_000)
    primes_arr = load_primes_from_file(primes_path, n_primes)
    self_test_c_engine(lib, primes_arr, n_primes)
    del primes_arr
    print(f"      Ready in {time.perf_counter() - t1:.2f}s ({n_primes:,} primes <= 2e8 -> {primes_path.name})", flush=True)

    # Phase 1: n3 = 74 (346-bit = 104 digits)
    p1_deadline = min(hard_deadline, time.time() + phase1_max_sec)
    print(f"\n[2/4] Phase 1: Attacking n3 = 74 (346 bits, 104 digits) — FLINT 18-thread SIQS + 10-core C ECM (B1=3M..11M, B2=100M..200M)...", flush=True)
    res74 = run_deep_phase(
        n3=74, lib_path=lib_path, primes_path=primes_path, n_primes=n_primes,
        phase_deadline_ts=p1_deadline, use_flint_threads=18, n_ecm_workers=10,
    )

    # Phase 2: n3 = 84 (409-bit = 123 digits) with ALL remaining time on 24 cores
    rem_sec = hard_deadline - time.time()
    print(f"\n[3/4] Phase 2: Attacking n3 = 84 (409 bits, 123 digits) — 24-core C ECM (B1=3M..11M, B2=100M..200M), budget={max(0.0, rem_sec):.0f}s...", flush=True)
    if rem_sec > 15.0:
        res84 = run_deep_phase(
            n3=84, lib_path=lib_path, primes_path=primes_path, n_primes=n_primes,
            phase_deadline_ts=hard_deadline, use_flint_threads=0, n_ecm_workers=24,
        )
    else:
        _, M84 = get_F_and_M(84)
        res84 = {"n3": 84, "cofactor_bits": M84.bit_length(), "cofactor_digits": len(str(M84)),
                 "found": None, "ecm_curves": 0, "elapsed_sec": 0.0, "flint_threads": 0, "ecm_workers": 0}

    total_wall = time.time() - t_wall0
    print(f"\n[4/4] Deep Sprint Summary (total wall = {total_wall:.2f}s / {total_budget_sec:.0f}s cap)")
    print("=" * 105)
    for r in (res74, res84):
        n3 = r["n3"]
        if r["found"] is not None:
            p = r["found"]["witness_p"]
            F, _ = get_F_and_M(n3)
            assert is_verified_prime(p) and F % p == 0 and F % (p * p) != 0
            print(f"  n3={n3:3d} ({r['cofactor_bits']} bits): CRACKED -> p = {p} ({len(str(p))} digits) "
                  f"PASS (exact) via {r['found']['method']} in {r['elapsed_sec']}s (ECM curves={r['ecm_curves']})")
        else:
            print(f"  n3={n3:3d} ({r['cofactor_bits']} bits): UNSOLVED after {r['elapsed_sec']}s "
                  f"(ECM curves={r['ecm_curves']} at B1=3M..11M, B2=100M..200M; FLINT threads={r['flint_threads']})")
    print("=" * 105)

    if out_json is not None:
        payload = {
            "total_wall_sec": round(total_wall, 2),
            "budget_sec": total_budget_sec,
            "res74": res74,
            "res84": res84,
        }
        # Convert large witness_p to str for JSON
        for key in ("res74", "res84"):
            if payload[key]["found"] is not None:
                payload[key]["found"] = dict(payload[key]["found"])
                payload[key]["found"]["witness_p"] = str(payload[key]["found"]["witness_p"])
        out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"Wrote deep sprint report -> {out_json}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdős #1108 (6, 9, n3) single-prime witness cracker")
    parser.add_argument("--sprint", action="store_true", help="Run 24-core 300s sprint on {58, 74, 84, 146}")
    parser.add_argument("--deep-sprint", action="store_true", help="Run 45-min hybrid FLINT-SIQS + 24-core deep ECM on {74, 84}")
    parser.add_argument("--budget", type=float, default=300.0, help="Wall-clock budget in seconds")
    parser.add_argument("--phase1-max", type=float, default=2200.0, help="Max seconds for Phase 1 (n3=74) in --deep-sprint")
    parser.add_argument("--workers", type=int, default=24, help="Parallel worker count (default: 24)")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional JSON path to save sprint results")
    args = parser.parse_args()

    if args.deep_sprint:
        run_deep_sprint(total_budget_sec=args.budget, phase1_max_sec=args.phase1_max, out_json=args.out_json)
    elif args.sprint:
        run_sprint(budget_sec=args.budget, n_workers=args.workers, out_json=args.out_json)
    else:
        # Independent exact verification of ALL 12 cracked (6, 9, n3) prime witnesses
        print("Verifying ALL 12/12 cracked (6, 9, n3) prime witnesses (and perfect-power exclusion)...")
        for n3 in ALL_12_TARGETS:
            F, M = get_F_and_M(n3)
            is_pp, _ = exact_kth_root_check(F)
            assert not is_pp
            info = KNOWN_WITNESSES_12[n3]
            p = info["witness_p"]
            assert is_verified_prime(p) and F % p == 0 and F % (p * p) != 0
            print(f"  n3={n3:3d} ({M.bit_length():3d} bits): p = {p} ({len(str(p))} digits) PASS (exact)")
        print("ALL 12/12 HARD (6, 9, n3) CASES 100% DISPROVED.")


if __name__ == "__main__":
    main()
