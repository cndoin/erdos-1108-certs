/*
 * G(m) largest-prime-factor tail statistics for Erdos #1108, Target 1.2b.
 * ========================================================================
 *
 * For m in [1, X] with n = m + 1 = prod p_i^{e_i}, r = omega(n):
 *
 *     v_p(m!) = (m - s_p(m)) / (p - 1)      Legendre, s_p = base-p digit sum
 *     G(m)    = gcd_{p | n} v_p(m!)         G(1) = 0
 *     P+(G)   = largest prime factor of G(m), defined only when G(m) > 1
 *
 * Only m with n composite are reported (G(m) >= 1 requires r >= 2, since a single
 * prime divisor makes G equal that one valuation, which vanishes only for n prime).
 *
 * Statistics produced
 * -------------------
 *   bucket[p+ category]   : exact counts of P+(G(m)) by range
 *   g_eq_1                : #{ m : G(m) == 1 }
 *   composite_count       : #{ m : m+1 composite }
 *   omega_ge2_g_gt1       : #{ m : omega(m+1) >= 2 and G(m) > 1 }
 *   sp1_eq_sp2            : within the above, #{ s_{p2}(m) == s_{p1}(m) } for the two
 *                           smallest prime factors p1 < p2 of m+1
 *   tail_beyond           : #{ P+(G(m)) > 2 ln X } with the first samples recorded
 *
 * Implementation: OpenMP segmented sieve. Each thread owns a contiguous sub-range, so
 * the hot loop needs no atomics. The distinct prime factors of n are obtained by walking
 * the multiples of every base prime p <= sqrt(X+1) and dividing p out; whatever remains
 * above 1 is a single prime.
 *
 * ABI (ctypes):
 *   gt_init(prime_limit)  -> number of base primes
 *   gt_scan(x_max, out)   -> 0 on success, -1 bad args, -2 allocation failure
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

#define GT_BLOCK   1048576u
#define GT_BUCKETS 11
#define GT_MAXFAC  8
#define GT_MAXSAMP 24

/*
 * Bucket layout
 *   0  P+ = 2
 *   1  P+ = 3
 *   2  P+ = 5
 *   3  P+ = 7
 *   4  11 <= P+ <= 19
 *   5  20 <= P+ <= 100
 *   6  101 <= P+ <= 1000
 *   7  P+ > 1000
 *   8  G(m) == 1              (no P+ defined)
 *   9  G(m) == 0              (m+1 prime; should stay 0 because we skip those)
 *  10  composite_count        (denominator bookkeeping, kept in the same array)
 */
#define GT_P2      0
#define GT_P3      1
#define GT_P5      2
#define GT_P7      3
#define GT_P11_19  4
#define GT_P20_100 5
#define GT_P101_1K 6
#define GT_PGT1K   7
#define GT_G1      8
#define GT_G0      9
#define GT_COMP    10

typedef struct {
    uint64_t b[GT_BUCKETS];
    uint64_t omega_ge2_g_gt1;
    uint64_t sp1_eq_sp2;
    uint64_t tail_beyond;              /* P+(G) > 2 ln X */
    uint64_t tail_samples;             /* number of samples stored */
    uint64_t samp_m[GT_MAXSAMP];
    uint64_t samp_n[GT_MAXSAMP];
    uint64_t samp_G[GT_MAXSAMP];
    uint64_t samp_P[GT_MAXSAMP];
    uint32_t samp_omega[GT_MAXSAMP];
    uint64_t samp_fac[GT_MAXSAMP][2 * GT_MAXFAC];
} GtOut;

static uint32_t *g_primes = NULL;
static uint32_t g_nprimes = 0;

EXPORT uint32_t gt_base_prime_count(void) { return g_nprimes; }

EXPORT int32_t gt_init(uint32_t prime_limit) {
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

/* exact v_p(m!) by floor sums */
static inline uint64_t vp_floor(uint64_t m, uint64_t p) {
    uint64_t s = 0, q = m / p;
    while (q) { s += q; q /= p; }
    return s;
}

/* sum of base-p digits of m */
static inline uint64_t s_p(uint64_t m, uint64_t p) {
    uint64_t s = 0;
    while (m) { s += m % p; m /= p; }
    return s;
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static inline int bucket_of_P(uint64_t P) {
    if (P == 2) return GT_P2;
    if (P == 3) return GT_P3;
    if (P == 5) return GT_P5;
    if (P == 7) return GT_P7;
    if (P <= 19) return GT_P11_19;
    if (P <= 100) return GT_P20_100;
    if (P <= 1000) return GT_P101_1K;
    return GT_PGT1K;
}

/*
 * gt_scan
 * --------
 *   x_max  : scan m in [1, x_max]
 *   out    : caller-owned GtOut, zeroed here
 *   ln_x2  : 2 * ln(x_max), the tail threshold
 * Returns 0 on success, -1 bad args, -2 allocation failure.
 */
EXPORT int32_t gt_scan(uint64_t x_max, GtOut *out, double ln_x2) {
    if (x_max < 1 || !out) return -1;
    if (g_nprimes == 0) return -1;
    memset(out, 0, sizeof(*out));

    int32_t oom = 0;
    GtOut total;
    memset(&total, 0, sizeof(total));

    uint64_t nblocks = (x_max + GT_BLOCK - 1) / GT_BLOCK;

    for (uint64_t b = 0; b < nblocks; b++) {
        uint64_t lo = b * GT_BLOCK + 1;
        uint64_t hi = lo + GT_BLOCK - 1;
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
            uint64_t a = lo + (uint64_t)((uint64_t)tid * (uint64_t)chunk);
            uint64_t bb = a + chunk - 1;
            if (bb > hi) bb = hi;

            GtOut local;
            memset(&local, 0, sizeof(local));

            if (a <= bb && a <= hi) {
                uint32_t len = (uint32_t)(bb - a + 1);
                uint64_t n_lo = a + 1;
                uint64_t n_hi = bb + 1;

                uint32_t *rem = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
                uint64_t *g   = (uint64_t *)malloc((size_t)len * sizeof(uint64_t));
                uint32_t *om  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
                uint32_t *fp  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
                uint32_t *sp  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));

                if (!rem || !g || !om || !fp || !sp) {
                    free(rem); free(g); free(om); free(fp); free(sp);
                    #pragma omp atomic
                    oom++;
                } else {
                    for (uint32_t j = 0; j < len; j++) {
                        rem[j] = (uint32_t)(n_lo + j);
                        g[j] = 0; om[j] = 0; fp[j] = 0; sp[j] = 0;
                    }

                    /* divide out every base prime dividing each n, smallest first */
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
                            else {
                                g[j] = gcd64(g[j], val);
                                if (sp[j] == 0) sp[j] = (uint32_t)p;   /* second smallest */
                            }
                            om[j]++;
                        }
                    }

                    for (uint32_t j = 0; j < len; j++) {
                        uint64_t m = a + (uint64_t)j;
                        uint64_t n = m + 1;

                        if (rem[j] > 1) {
                            uint64_t q = rem[j];
                            uint64_t val = vp_floor(m, q);
                            if (om[j] == 0) { g[j] = val; fp[j] = (uint32_t)q; }
                            else {
                                g[j] = gcd64(g[j], val);
                                if (sp[j] == 0) sp[j] = (uint32_t)q;
                            }
                            om[j]++;
                            rem[j] = 1;
                        }

                        /* skip n prime: omega == 1 and the single factor is n itself */
                        if (om[j] == 1 && (uint64_t)fp[j] == n) continue;

                        local.b[GT_COMP]++;

                        if (g[j] == 0) { local.b[GT_G0]++; continue; }
                        if (g[j] == 1) { local.b[GT_G1]++; continue; }

                        /* P+(G): factor the gcd */
                        uint64_t P = 1;
                        uint64_t t = g[j];
                        for (uint32_t pi = 0; pi < g_nprimes; pi++) {
                            uint64_t p = g_primes[pi];
                            if (p * p > t) break;
                            if (t % p == 0) {
                                P = p;
                                while (t % p == 0) t /= p;
                            }
                        }
                        if (t > 1) P = t;
                        if (P == 0) P = 1;

                        local.b[bucket_of_P(P)]++;

                        if (om[j] >= 2) {
                            local.omega_ge2_g_gt1++;
                            uint32_t p1 = fp[j], p2 = sp[j];
                            if (p1 && p2) {
                                if (s_p(m, p2) == s_p(m, p1)) local.sp1_eq_sp2++;
                            }
                        }

                        if ((double)P > ln_x2) {
                            local.tail_beyond++;
                            if (local.tail_samples < GT_MAXSAMP) {
                                uint64_t k = local.tail_samples;
                                local.samp_m[k] = m;
                                local.samp_n[k] = n;
                                local.samp_G[k] = g[j];
                                local.samp_P[k] = P;
                                local.samp_omega[k] = om[j];
                                /* record the factorisation of G, not of n */
                                uint64_t tt = g[j];
                                int32_t f = 0;
                                for (uint32_t pi2 = 0; pi2 < g_nprimes && tt > 1 &&
                                         f < GT_MAXFAC; pi2++) {
                                    uint64_t pp = g_primes[pi2];
                                    if (pp * pp > tt) break;
                                    if (tt % pp == 0) {
                                        uint32_t e2 = 0;
                                        while (tt % pp == 0) { tt /= pp; e2++; }
                                        local.samp_fac[k][2 * f + 0] = pp;
                                        local.samp_fac[k][2 * f + 1] = e2;
                                        f++;
                                    }
                                }
                                if (tt > 1 && f < GT_MAXFAC) {
                                    local.samp_fac[k][2 * f + 0] = tt;
                                    local.samp_fac[k][2 * f + 1] = 1;
                                    f++;
                                }
                                local.samp_fac[k][2 * f + 0] = 0;
                                local.samp_fac[k][2 * f + 1] = 0;
                                local.tail_samples++;
                            }
                        }
                    }

                    free(rem); free(g); free(om); free(fp); free(sp);
                }
            }

            #pragma omp critical
            {
                for (int i = 0; i < GT_BUCKETS; i++) total.b[i] += local.b[i];
                total.omega_ge2_g_gt1 += local.omega_ge2_g_gt1;
                total.sp1_eq_sp2 += local.sp1_eq_sp2;
                total.tail_beyond += local.tail_beyond;
                for (uint64_t k = 0; k < local.tail_samples && total.tail_samples < GT_MAXSAMP; k++) {
                    uint64_t t2 = total.tail_samples;
                    total.samp_m[t2] = local.samp_m[k];
                    total.samp_n[t2] = local.samp_n[k];
                    total.samp_G[t2] = local.samp_G[k];
                    total.samp_P[t2] = local.samp_P[k];
                    total.samp_omega[t2] = local.samp_omega[k];
                    memcpy(total.samp_fac[t2], local.samp_fac[k], sizeof(local.samp_fac[k]));
                    total.tail_samples++;
                }
            }
        }

        if (oom) return -2;
    }

    *out = total;
    return 0;
}
