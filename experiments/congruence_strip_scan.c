/*
 * congruence_strip_scan.c
 *
 * Deterministic C11 scanner for Stage 2 (Congruence Stripping) up to X <= 10^8.
 * Measures exact counts of valuation locking, Wilson (m = p - 1) obstruction,
 * and Gauss-Wilson / Anton quotient obstructions (F(S)/p^{v_p(m!)} mod p)
 * for both squares (k = 2) and all perfect powers (k >= 2).
 *
 * Zero probabilistic tests; pure integer arithmetic.
 */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

static inline uint32_t vp_fact_u32(uint32_t m, uint32_t p) {
    uint32_t s = 0;
    uint32_t q = m / p;
    while (q) {
        s += q;
        q /= p;
    }
    return s;
}

static inline uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t mod) {
    return (a * b) % mod;
}

static uint64_t powmod_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = mulmod_u64(res, base, mod);
        base = mulmod_u64(base, base, mod);
        exp >>= 1;
    }
    return res;
}

/* Exact Jacobi / Legendre symbol (a / p) for odd prime p, returns +1 or -1 (0 if p | a). */
static int legendre_u32(uint32_t a, uint32_t p) {
    uint32_t n = a % p;
    if (n == 0) return 0;
    uint32_t m = p;
    int t = 1;
    while (n != 0) {
        while ((n & 1u) == 0) {
            n >>= 1;
            uint32_t r = m & 7u;
            if (r == 3u || r == 5u) t = -t;
        }
        uint32_t tmp = n;
        n = m;
        m = tmp;
        if ((n & 3u) == 3u && (m & 3u) == 3u) t = -t;
        n %= m;
    }
    return (m == 1u) ? t : 0;
}

static inline uint32_t gcd_u32(uint32_t a, uint32_t b) {
    while (b) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Compute exact unit u_p(m) = ((-1)^{v_p(m!)} * prod_j d_j!) mod p for odd prime p. */
static uint32_t unit_mod_p_general(uint32_t m, uint32_t p, uint32_t v,
                                   const uint32_t *small_fact, const int32_t *small_off, uint32_t small_limit) {
    uint64_t prod = 1;
    uint32_t t = m;
    while (t > 0) {
        uint32_t d = t % p;
        t /= p;
        if (d >= 2) {
            if (d == p - 1) {
                /* Wilson: (p-1)! == -1 mod p */
                prod = (p - prod) % p;
            } else if (p <= small_limit && small_off[p] >= 0) {
                prod = mulmod_u64(prod, small_fact[small_off[p] + d], p);
            } else {
                uint64_t f = 1;
                for (uint32_t i = 2; i <= d; ++i) {
                    f = (f * i) % p;
                }
                prod = mulmod_u64(prod, f, p);
            }
        }
    }
    if (v & 1u) {
        prod = (p - prod) % p;
    }
    return (uint32_t)prod;
}

/* Fast Legendre symbol (u_p(m) / p) when v is even, using L2-cached table for p <= small_limit. */
static int legendre_unit_even_v(uint32_t m, uint32_t p,
                                const int8_t *small_leg, const int32_t *small_off, uint32_t small_limit) {
    if (p <= small_limit && small_off[p] >= 0) {
        int s = 1;
        const int8_t *tab = small_leg + small_off[p];
        uint32_t t = m;
        while (t > 0) {
            uint32_t d = t % p;
            t /= p;
            if (d >= 2) s *= tab[d];
        }
        return s;
    }
    /* Large odd prime p > small_limit (<= 10^8+1): at most 3 base-p digits */
    uint64_t prod = 1;
    uint32_t t = m;
    while (t > 0) {
        uint32_t d = t % p;
        t /= p;
        if (d >= 2) {
            if (d == p - 1) {
                prod = (p - prod) % p;
            } else {
                uint64_t f = 1;
                for (uint32_t i = 2; i <= d; ++i) {
                    f = (f * i) % p;
                }
                prod = mulmod_u64(prod, f, p);
            }
        }
    }
    return legendre_u32((uint32_t)prod, p);
}

/*
 * Output layout per checkpoint (10 uint64_t values):
 *   0: prime_total                (m+1 prime)
 *   1: prime_mod4_eq3_wilson      (m+1 = p == 3 mod 4; killed for squares by Wilson)
 *   2: prime_sq_survivor          (m+1 = 2 or p == 1 mod 4; survives square Wilson)
 *   3: sq_val_locked              (m+1 composite, exists p | m+1 with v_p(m!) odd)
 *   4: sq_quotient_only_killed    (m+1 composite, all v_p even, killed by Gauss-Wilson Legendre = -1)
 *   5: sq_comp_unexcluded         (m+1 composite, survives both square valuation & quotient)
 *   6: U_sq_total                 (= prime_sq_survivor + sq_comp_unexcluded)
 *   7: all_k_G_eq_1               (G(m) = 1; excluded for all k >= 2 by valuation locking)
 *   8: all_k_quotient_extra_killed(m+1 composite, G(m) > 1, every prime q | G(m) killed by quotient nonresidue)
 *   9: U_all_total                (= X - all_k_G_eq_1 - all_k_quotient_extra_killed)
 */
EXPORT int32_t run_congruence_strip_scan(
    uint32_t max_x,
    const uint32_t *checkpoints,
    int32_t num_cp,
    uint64_t *out_counts
) {
    if (max_x < 2 || num_cp <= 0) return -1;
    uint32_t lim = max_x + 1;

    uint32_t *spf = (uint32_t *)calloc((size_t)(lim + 1), sizeof(uint32_t));
    if (!spf) return -2;

    /* Sieve smallest prime factor up to lim */
    for (uint32_t i = 2; i <= lim; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            if ((uint64_t)i * i <= lim) {
                for (uint32_t j = i * i; j <= lim; j += i) {
                    if (spf[j] == 0) spf[j] = i;
                }
            }
        }
    }

    /* Precompute factorial mod p and Legendre(d! / p) for all odd primes p <= 2000 */
    const uint32_t SMALL_LIM = 2000;
    int32_t *small_off = (int32_t *)malloc((size_t)(SMALL_LIM + 1) * sizeof(int32_t));
    if (!small_off) {
        free(spf);
        return -3;
    }
    uint32_t total_slots = 0;
    for (uint32_t p = 0; p <= SMALL_LIM; ++p) {
        if (p >= 3 && spf[p] == p) {
            small_off[p] = (int32_t)total_slots;
            total_slots += p;
        } else {
            small_off[p] = -1;
        }
    }
    uint32_t *small_fact = (uint32_t *)malloc((size_t)total_slots * sizeof(uint32_t));
    int8_t *small_leg = (int8_t *)malloc((size_t)total_slots * sizeof(int8_t));
    if (!small_fact || !small_leg) {
        free(small_leg);
        free(small_fact);
        free(small_off);
        free(spf);
        return -4;
    }
    for (uint32_t p = 3; p <= SMALL_LIM; ++p) {
        if (small_off[p] >= 0) {
            uint32_t off = (uint32_t)small_off[p];
            uint64_t f = 1;
            small_fact[off] = 1;
            small_leg[off] = 1;
            for (uint32_t d = 1; d < p; ++d) {
                f = (f * d) % p;
                small_fact[off + d] = (uint32_t)f;
                small_leg[off + d] = (int8_t)legendre_u32((uint32_t)f, p);
            }
        }
    }

    uint64_t c_prime_total = 0;
    uint64_t c_prime_mod4_3 = 0;
    uint64_t c_prime_sq_surv = 0;
    uint64_t c_sq_val_locked = 0;
    uint64_t c_sq_quot_only = 0;
    uint64_t c_sq_comp_unexcl = 0;
    uint64_t c_all_g1 = 0;
    uint64_t c_all_quot_extra = 0;

    int32_t cp_idx = 0;
    uint32_t pfs[16];
    uint32_t vals[16];

    for (uint32_t m = 1; m <= max_x; ++m) {
        uint32_t M = m + 1;
        if (spf[M] == M) {
            /* m + 1 is prime */
            c_prime_total++;
            if ((M & 3u) == 3u) {
                c_prime_mod4_3++;
            } else {
                c_prime_sq_surv++;
            }
        } else {
            /* Factor M = m + 1 into distinct primes */
            uint32_t t = M;
            int np = 0;
            while (t > 1) {
                uint32_t p = spf[t];
                pfs[np++] = p;
                while (t % p == 0) t /= p;
            }
            uint32_t g = 0;
            int any_odd = 0;
            for (int i = 0; i < np; ++i) {
                uint32_t v = vp_fact_u32(m, pfs[i]);
                vals[i] = v;
                if (v & 1u) any_odd = 1;
                g = gcd_u32(g, v);
            }

            if (any_odd) {
                c_sq_val_locked++;
            } else {
                /* All v_p(m!) are even -> test Gauss-Wilson quotient Legendre symbol for each odd p | M */
                int sq_killed = 0;
                for (int i = 0; i < np; ++i) {
                    uint32_t p = pfs[i];
                    if (p == 2) continue;
                    if (legendre_unit_even_v(m, p, small_leg, small_off, SMALL_LIM) == -1) {
                        sq_killed = 1;
                        break;
                    }
                }
                if (sq_killed) {
                    c_sq_quot_only++;
                } else {
                    c_sq_comp_unexcl++;
                }
            }

            if (g == 1) {
                c_all_g1++;
            } else {
                /* Check if EVERY prime divisor q | g is killed by some odd p | M with q | (p-1) */
                uint32_t gt = g;
                int all_q_killed = 1;
                while (gt > 1) {
                    uint32_t q = spf[gt];
                    while (gt % q == 0) gt /= q;
                    int q_killed = 0;
                    for (int i = 0; i < np; ++i) {
                        uint32_t p = pfs[i];
                        if (p == 2 || ((p - 1) % q != 0)) continue;
                        uint32_t u = unit_mod_p_general(m, p, vals[i], small_fact, small_off, SMALL_LIM);
                        if (powmod_u64(u, (p - 1) / q, p) != 1) {
                            q_killed = 1;
                            break;
                        }
                    }
                    if (!q_killed) {
                        all_q_killed = 0;
                        break;
                    }
                }
                if (all_q_killed) {
                    c_all_quot_extra++;
                }
            }
        }

        if (cp_idx < num_cp && m == checkpoints[cp_idx]) {
            uint64_t *row = out_counts + (size_t)cp_idx * 10;
            row[0] = c_prime_total;
            row[1] = c_prime_mod4_3;
            row[2] = c_prime_sq_surv;
            row[3] = c_sq_val_locked;
            row[4] = c_sq_quot_only;
            row[5] = c_sq_comp_unexcl;
            row[6] = c_prime_sq_surv + c_sq_comp_unexcl;
            row[7] = c_all_g1;
            row[8] = c_all_quot_extra;
            row[9] = (uint64_t)m - c_all_g1 - c_all_quot_extra;
            cp_idx++;
        }
    }

    free(small_leg);
    free(small_fact);
    free(small_off);
    free(spf);
    return 0;
}
