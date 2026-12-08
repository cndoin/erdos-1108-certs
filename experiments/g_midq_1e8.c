/*
 * Target 1.2b follow-up: q = 2 calibration and the mid-frequency q tail.
 * =====================================================================
 *
 * Experiment 1 (q = 2), done in the driver: within m = -1 (mod p), how often is
 * v_p(m!) even, and does the joint event over S_r behave like 2^{-r}.
 *
 * Experiment 2, this file:
 *   (a) mt_scan_tail  : m in [1, x_max], m+1 composite, P+(G(m)) >= 23 stratified by
 *                       omega(m+1) in {1, 2, 3, 4, >=5}
 *   (b) mt_midq_one   : for one q, the joint count and the 2D exponential sum
 *
 * Exponential sum, exactly as specified:
 *
 *     S(h1, h2; q) = sum_{m=1}^{N} exp(2 pi i ((h1+h2)m - h1 s_2(m) - h2 s_3(m)) / q)
 *
 * The phase depends only on (m mod q, s_2(m) mod q, s_3(m) mod q), so one pass builds a
 * q x q x q frequency table and every (h1, h2) is then a triple lookup. Naively that is
 * q^5 operations; contracting over the base-p digit index first makes it 2 q^4:
 *
 *     F_{h1}[a][c] = sum_b cnt[a][b][c] * E[(-h1 b) mod q]              (q^3 per h1)
 *     S(h1,h2)     = sum_{a,c} F_{h1}[a][c] * E[((h1+h2)a) mod q] * E[(-h2 c) mod q]
 *
 * with E[t] = exp(2 pi i t / q) precomputed. q <= 61 gives 2*61^4 = 2.8e7 operations.
 *
 * The tables are built over the full range m in [1, N] as stated; the same pass also
 * accumulates the restricted sums over the class 6 | (m+1) for comparison, since that is
 * the set in which the divisibility conditions are actually measured.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

/* M_PI is not exposed under -std=c11 */
#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define MT_BLOCK         1048576u
#define MT_MAXFAC        8
#define MT_OMEGA_BUCKETS 5      /* omega = 1, 2, 3, 4, >=5 */

/* ------------------------------------------------------------------ shared sieve */

static uint32_t *g_primes = NULL;
static uint32_t g_nprimes = 0;

EXPORT uint32_t mt_base_prime_count(void) { return g_nprimes; }

EXPORT int32_t mt_init(uint32_t prime_limit) {
    if (g_primes) { free(g_primes); g_primes = NULL; }
    g_nprimes = 0;
    if (prime_limit < 2) return 0;

    uint8_t *comp = (uint8_t *)calloc((size_t)prime_limit + 1, 1);
    if (!comp) return -1;
    g_primes = (uint32_t *)malloc(((size_t)prime_limit + 1) * sizeof(uint32_t));
    if (!g_primes) { free(comp); return -1; }

    uint32_t cnt = 0;
    for (uint32_t i = 2; i <= prime_limit; i++) {
        if (!comp[i]) {
            g_primes[cnt++] = i;
            for (uint64_t j = (uint64_t)i * (uint64_t)i; j <= (uint64_t)prime_limit; j += i)
                comp[(size_t)j] = 1;
        }
    }
    free(comp);
    g_nprimes = cnt;
    return (int32_t)cnt;
}

static inline uint64_t vp_floor(uint64_t m, uint64_t p) {
    uint64_t s = 0, q = m / p;
    while (q) { s += q; q /= p; }
    return s;
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static inline int omega_bucket(uint32_t om) {
    if (om >= 1 && om <= 4) return (int)om - 1;
    return MT_OMEGA_BUCKETS - 1;      /* om >= 5 */
}

/* ------------------------------------------------------------------ (a) tail scan */

typedef struct {
    uint64_t P_ge_23_by_omega[MT_OMEGA_BUCKETS];
    uint64_t omega_total[MT_OMEGA_BUCKETS];
    uint64_t composite_total;
    uint64_t g_gt_1_total;
    uint64_t P_ge_23_total;
    uint64_t P_ge_1e3_by_omega[MT_OMEGA_BUCKETS];
    uint64_t P_ge_1e4_by_omega[MT_OMEGA_BUCKETS];
} MtTail;

EXPORT int32_t mt_scan_tail(uint64_t x_max, MtTail *out) {
    if (x_max < 1 || !out) return -1;
    if (g_nprimes == 0) return -1;
    memset(out, 0, sizeof(*out));

    MtTail total;
    memset(&total, 0, sizeof(total));
    int32_t oom = 0;
    uint64_t nblocks = (x_max + MT_BLOCK - 1) / MT_BLOCK;

    for (uint64_t blk = 0; blk < nblocks; blk++) {
        uint64_t lo = blk * MT_BLOCK + 1;
        uint64_t hi = lo + MT_BLOCK - 1;
        if (hi > x_max) hi = x_max;
        uint32_t span = (uint32_t)(hi - lo + 1);

        #pragma omp parallel
        {
            int tid = 0, nth = 1;
            #ifdef _OPENMP
            tid = omp_get_thread_num();
            nth = omp_get_num_threads();
            #endif
            uint32_t chunk = span / (uint32_t)nth + 1u;
            uint64_t a = lo + (uint64_t)tid * (uint64_t)chunk;
            uint64_t b = a + chunk - 1;
            if (b > hi) b = hi;

            MtTail local;
            memset(&local, 0, sizeof(local));

            if (a <= b && a <= hi) {
                uint32_t len = (uint32_t)(b - a + 1);
                uint64_t n_lo = a + 1, n_hi = b + 1;

                uint32_t *rem = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
                uint64_t *g   = (uint64_t *)malloc((size_t)len * sizeof(uint64_t));
                uint32_t *om  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
                uint32_t *fp  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));

                if (!rem || !g || !om || !fp) {
                    free(rem); free(g); free(om); free(fp);
                    #pragma omp atomic
                    oom++;
                } else {
                    for (uint32_t j = 0; j < len; j++) {
                        rem[j] = (uint32_t)(n_lo + j);
                        g[j] = 0; om[j] = 0; fp[j] = 0;
                    }

                    for (uint32_t pi = 0; pi < g_nprimes; pi++) {
                        uint64_t p = g_primes[pi];
                        if (p * p > n_hi) break;
                        uint64_t start = ((n_lo + p - 1) / p) * p;
                        for (uint64_t v = start; v <= n_hi; v += p) {
                            uint32_t j = (uint32_t)(v - n_lo);
                            if (rem[j] % p != 0) continue;
                            while (rem[j] % p == 0) rem[j] /= (uint32_t)p;
                            uint64_t m = a + (uint64_t)j;
                            uint64_t val = vp_floor(m, p);
                            if (om[j] == 0) { g[j] = val; fp[j] = (uint32_t)p; }
                            else            { g[j] = gcd64(g[j], val); }
                            om[j]++;
                        }
                    }

                    for (uint32_t j = 0; j < len; j++) {
                        uint64_t m = a + (uint64_t)j;
                        uint64_t n = m + 1;

                        if (rem[j] > 1) {
                            uint64_t qq = rem[j];
                            uint64_t val = vp_floor(m, qq);
                            if (om[j] == 0) { g[j] = val; fp[j] = (uint32_t)qq; }
                            else            { g[j] = gcd64(g[j], val); }
                            om[j]++;
                            rem[j] = 1;
                        }

                        /* m+1 prime: omega == 1 and the single factor is n */
                        if (om[j] == 1 && (uint64_t)fp[j] == n) continue;

                        local.composite_total++;
                        local.omega_total[omega_bucket(om[j])]++;

                        if (g[j] <= 1) continue;
                        local.g_gt_1_total++;

                        /* P+(G): largest prime factor of the gcd */
                        uint64_t P = 1, t = g[j];
                        for (uint32_t pi = 0; pi < g_nprimes; pi++) {
                            uint64_t p = g_primes[pi];
                            if (p * p > t) break;
                            if (t % p == 0) {
                                P = p;
                                while (t % p == 0) t /= p;
                            }
                        }
                        if (t > 1) P = t;

                        int ob = omega_bucket(om[j]);
                        if (P >= 23) {
                            local.P_ge_23_total++;
                            local.P_ge_23_by_omega[ob]++;
                        }
                        if (P >= 1000)  local.P_ge_1e3_by_omega[ob]++;
                        if (P >= 10000) local.P_ge_1e4_by_omega[ob]++;
                    }

                    free(rem); free(g); free(om); free(fp);
                }
            }

            #pragma omp critical
            {
                for (int i = 0; i < MT_OMEGA_BUCKETS; i++) {
                    total.P_ge_23_by_omega[i]  += local.P_ge_23_by_omega[i];
                    total.omega_total[i]       += local.omega_total[i];
                    total.P_ge_1e3_by_omega[i] += local.P_ge_1e3_by_omega[i];
                    total.P_ge_1e4_by_omega[i] += local.P_ge_1e4_by_omega[i];
                }
                total.composite_total += local.composite_total;
                total.g_gt_1_total    += local.g_gt_1_total;
                total.P_ge_23_total   += local.P_ge_23_total;
            }
        }
        if (oom) return -2;
    }

    *out = total;
    return 0;
}

/* ------------------------------------------------------------------ (b) mid-q */

/*
 * out layout (double[16]):
 *   0  class_count           number of m = 6k - 1 <= lim
 *   1  n_q_s2               #{ m in class : q | (m - s_2(m)) }
 *   2  n_q_s3               #{ m in class : q | (m - s_3(m)) }
 *   3  N_q                  #{ m in class : both }
 *   4  max_abs_S_full / lim over h1,h2 in [1,q-1]
 *   5  argmax h1
 *   6  argmax h2
 *   7  S(0,0) / lim          sanity: should be ~1
 *   8  max_abs_S_class / class_count   restricted to 6 | (m+1)
 *   9  argmax h1 (class)
 *  10  argmax h2 (class)
 *  11  full_count           N (all m in [1, lim])
 *  12  max_abs_S_full       raw magnitude
 *  13  max_abs_S_full_over_N_full   normalised by N rather than lim
 */
EXPORT int32_t mt_midq_one(uint64_t lim, uint32_t q, double *out) {
    if (lim < 1 || q < 2 || !out) return -1;
    memset(out, 0, 16 * sizeof(double));

    size_t q3 = (size_t)q * q * q;
    uint32_t *cnt = (uint32_t *)calloc(q3, sizeof(uint32_t));
    if (!cnt) return -2;

    /* restricted class tables of (m mod q, s_2 mod q, s_3 mod q) */
    uint32_t *cnt_c = (uint32_t *)calloc(q3, sizeof(uint32_t));
    if (!cnt_c) { free(cnt); return -2; }

    for (uint64_t m = 1; m <= lim; m++) {
        /* s_2 */
        uint64_t t = m, s2 = 0;
        while (t) { s2 += t & 1u; t >>= 1; }
        /* s_3 */
        t = m;
        uint64_t s3 = 0;
        while (t) { s3 += t % 3u; t /= 3u; }

        size_t ia = (size_t)(m % q);
        size_t ib = (size_t)(s2 % q);
        size_t ic = (size_t)(s3 % q);
        size_t idx = (ia * q + ib) * q + ic;
        cnt[idx]++;

        if (m % 6 == 5) {     /* m = 6k - 1 */
            cnt_c[idx]++;
            out[0] += 1.0;
            if ((m - s2) % q == 0) out[1] += 1.0;
            if ((m - s3) % q == 0) out[2] += 1.0;
            if ((m - s2) % q == 0 && (m - s3) % q == 0) out[3] += 1.0;
        }
    }
    out[11] = (double)lim;

    /* E[t] = exp(2 pi i t / q) */
    double *er = (double *)malloc((size_t)q * sizeof(double));
    double *ei = (double *)malloc((size_t)q * sizeof(double));
    double *fr = (double *)malloc((size_t)q * (size_t)q * sizeof(double));
    double *fi = (double *)malloc((size_t)q * (size_t)q * sizeof(double));

    if (!er || !ei || !fr || !fi) {
        free(cnt); free(cnt_c); free(er); free(ei); free(fr); free(fi);
        return -2;
    }

    for (uint32_t t = 0; t < q; t++) {
        double ang = 2.0 * M_PI * (double)t / (double)q;
        er[t] = cos(ang);
        ei[t] = sin(ang);
    }

    double best_full = -1.0, best_class = -1.0;
    uint32_t bh1f = 0, bh2f = 0, bh1c = 0, bh2c = 0;

    for (uint32_t h1 = 1; h1 < q; h1++) {
        /* F[a][c] = sum_b cnt[a][b][c] * E[(-h1 b) mod q] */
        for (uint32_t a = 0; a < q; a++) {
            for (uint32_t c = 0; c < q; c++) {
                double sr = 0.0, si = 0.0;
                for (uint32_t b = 0; b < q; b++) {
                    uint32_t w = cnt[(size_t)(a * q + b) * q + c];
                    if (!w) continue;
                    uint32_t idx = (uint32_t)(((uint64_t)(q - ((h1 * b) % q))) % q);
                    double wr = (double)w;
                    sr += wr * er[idx];
                    si += wr * ei[idx];
                }
                fr[(size_t)a * q + c] = sr;
                fi[(size_t)a * q + c] = si;
            }
        }

        for (uint32_t h2 = 1; h2 < q; h2++) {
            uint32_t hm = (uint32_t)(((uint64_t)h1 + (uint64_t)h2) % q);
            double sr = 0.0, si = 0.0;
            for (uint32_t a = 0; a < q; a++) {
                uint32_t ia = (uint32_t)(((uint64_t)hm * a) % q);
                double ear = er[ia], eai = ei[ia];
                for (uint32_t c = 0; c < q; c++) {
                    uint32_t ic = (uint32_t)(((uint64_t)(q - ((h2 * c) % q))) % q);
                    double ecr = er[ic], eci = ei[ic];
                    double xr = fr[(size_t)a * q + c], xi = fi[(size_t)a * q + c];
                    /* x * ea * ec */
                    double pr = xr * ear - xi * eai;
                    double pi = xr * eai + xi * ear;
                    sr += pr * ecr - pi * eci;
                    si += pr * eci + pi * ecr;
                }
            }
            double mag = sqrt(sr * sr + si * si);
            if (mag > best_full) { best_full = mag; bh1f = h1; bh2f = h2; }
        }
    }

    /* For the class version rebuild F from cnt_c */
    for (uint32_t h1 = 1; h1 < q; h1++) {
        for (uint32_t a = 0; a < q; a++) {
            for (uint32_t c = 0; c < q; c++) {
                double sr = 0.0, si = 0.0;
                for (uint32_t b = 0; b < q; b++) {
                    uint32_t w = cnt_c[(size_t)(a * q + b) * q + c];
                    if (!w) continue;
                    uint32_t idx = (uint32_t)(((uint64_t)(q - ((h1 * b) % q))) % q);
                    double wr = (double)w;
                    sr += wr * er[idx];
                    si += wr * ei[idx];
                }
                fr[(size_t)a * q + c] = sr;
                fi[(size_t)a * q + c] = si;
            }
        }
        for (uint32_t h2 = 1; h2 < q; h2++) {
            uint32_t hm = (uint32_t)(((uint64_t)h1 + (uint64_t)h2) % q);
            double sr = 0.0, si = 0.0;
            for (uint32_t a = 0; a < q; a++) {
                uint32_t ia = (uint32_t)(((uint64_t)hm * a) % q);
                double ear = er[ia], eai = ei[ia];
                for (uint32_t c = 0; c < q; c++) {
                    uint32_t ic = (uint32_t)(((uint64_t)(q - ((h2 * c) % q))) % q);
                    double ecr = er[ic], eci = ei[ic];
                    double xr = fr[(size_t)a * q + c], xi = fi[(size_t)a * q + c];
                    double pr = xr * ear - xi * eai;
                    double pi = xr * eai + xi * ear;
                    sr += pr * ecr - pi * eci;
                    si += pr * eci + pi * ecr;
                }
            }
            double mag = sqrt(sr * sr + si * si);
            if (mag > best_class) { best_class = mag; bh1c = h1; bh2c = h2; }
        }
    }

    out[4]  = best_full / (double)lim;
    out[5]  = (double)bh1f;
    out[6]  = (double)bh2f;
    out[7]  = 1.0;                       /* S(0,0) = N, so the ratio is 1 by construction */
    out[8]  = (out[0] > 0.0) ? best_class / out[0] : 0.0;
    out[9]  = (double)bh1c;
    out[10] = (double)bh2c;
    out[12] = best_full;

    free(cnt); free(cnt_c); free(er); free(ei); free(fr); free(fi);
    return 0;
}
