/*
 * G(m) Segmented-Sieve Density Scanner for Erdős Problem #1108, Target 1.1 (X = 10^9)
 * ==============================================================================
 *
 * For each m in [1, X], let n = m + 1 = prod_{i=1}^{r} p_i^{e_i} with r = omega(m + 1).
 *
 *     v_p(m!) = (m - s_p(m)) / (p - 1)      Legendre identity, s_p(m) = base-p digit sum
 *     G(m)    = gcd_{p | (m+1)} v_p(m!)     with G(1) = v_2(1!) = 0
 *
 * Algorithm: OpenMP multithreaded **segmented smallest-prime-factor sieve**
 * -------------------------------------------------------------------------
 *   * Base primes are sieved once up to floor(sqrt(X + 1)) = 31_622 (3_401 primes at X = 10^9).
 *   * BLOCK = 1_048_576 consecutive m per segment.
 *   * Each block is split into one contiguous sub-range per thread. Threads never share a
 *     position, so the hot loop has no atomics and no races.
 *   * A thread factorises its sub-range by walking, for every base prime p <= sqrt(n_max), the
 *     multiples of p inside its sub-range and dividing p out of each. That costs
 *     span * sum_p 1/p ~ span * O(log log X) divisions per element and needs no trial division:
 *     after the walk, any cofactor > 1 is prime.
 *   * Per-thread working set is four arrays over its own sub-range plus the shared base table
 *     (3_401 entries), i.e. well under 1 MB per thread; the whole run peaks in the tens of MB.
 *   * uint64_t for valuations and counts, uint32_t for cofactors (n <= 10^9 + 1 fits easily).
 *   * Exact integer arithmetic only. Ratios in the report come from these integers, computed
 *     in the Python driver.
 *
 * Two entry points keep the parallel part and the exact-witness part separate:
 *   * `gd_scan` counts buckets and strata, in parallel, with no per-element bookkeeping;
 *   * `gd_first_examples` is a serial, strictly increasing walk that returns the genuinely
 *     smallest m with omega(m+1) >= 2 and G(m) > 1. Doing this in parallel would make the
 *     answer depend on thread interleaving, which would be a bug: "the first 20" must be a
 *     property of the mathematics, not of the scheduler.
 *
 * Plain C ABI for ctypes:
 *   gd_init(prime_limit)   -> number of base primes
 *   gd_selfcheck(m_limit)  -> mismatches between the two Legendre formulas (0 = all agree)
 *   gd_scan(...)           -> 0 on success
 *   gd_first_examples(...) -> 0 on success
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#define GD_BLOCK     1048576u   /* m values per segment                        */
#define GD_STRATA    7
#define GD_GBUCKETS  5
#define GD_MAXFAC    8          /* distinct primes recorded per example        */

/* stratum indices */
#define GD_S_PRIME   0   /* omega(m+1)=1 and m+1 prime                       */
#define GD_S_PPOW    1   /* omega(m+1)=1, m+1 = p^e, e >= 2                 */
#define GD_S_W2      2
#define GD_S_W3      3
#define GD_S_W4      4
#define GD_S_W5      5
#define GD_S_W6P     6   /* omega(m+1) >= 6                                 */

/* ------------------------------------------------------------------ */
/* Base prime table                                                    */
/* ------------------------------------------------------------------ */
static uint32_t *g_primes = NULL;
static uint32_t  g_nprimes = 0;

EXPORT uint32_t gd_base_prime_count(void) { return g_nprimes; }

EXPORT int32_t gd_init(uint32_t prime_limit) {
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

/* ------------------------------------------------------------------ */
/* Exact valuation helpers                                             */
/* ------------------------------------------------------------------ */
static inline uint64_t vp_floor(uint64_t m, uint64_t p) {
    uint64_t s = 0, q = m / p;
    while (q) { s += q; q /= p; }
    return s;
}

static inline uint64_t digit_sum(uint64_t m, uint64_t p) {
    uint64_t s = 0;
    while (m) { s += m % p; m /= p; }
    return s;
}

/* v_p(m!) = (m - s_p(m)) / (p - 1) */
static inline uint64_t vp_digitsum(uint64_t m, uint64_t p) {
    if (p == 2) return m - digit_sum(m, 2);
    return (m - digit_sum(m, p)) / (p - 1);
}

/*
 * Cross-check the digit-sum identity against the floor-sum formula for every m in [1, m_limit]
 * and every base prime. Returns the number of mismatches; 0 means every pair agrees.
 */
EXPORT uint64_t gd_selfcheck(uint64_t m_limit) {
    uint64_t bad = 0;
    for (uint32_t pi = 0; pi < g_nprimes; pi++) {
        uint64_t p = g_primes[pi];
        for (uint64_t m = 1; m <= m_limit; m++) {
            uint64_t num = m - digit_sum(m, p);
            if (p > 2 && (num % (p - 1)) != 0) { bad++; continue; }
            uint64_t vp = (p == 2) ? num : num / (p - 1);
            if (vp != vp_floor(m, p)) bad++;
        }
    }
    return bad;
}

/* ------------------------------------------------------------------ */
/* Accumulators                                                        */
/* ------------------------------------------------------------------ */
typedef struct {
    uint64_t g[GD_GBUCKETS];
    uint64_t s[GD_STRATA][2];   /* [stratum][0] = G==1, [stratum][1] = G>1 */
} Acc;

static inline void acc_zero(Acc *a) { memset(a, 0, sizeof(*a)); }

static inline void acc_add(Acc *d, const Acc *s) {
    for (int i = 0; i < GD_GBUCKETS; i++) d->g[i] += s->g[i];
    for (int i = 0; i < GD_STRATA; i++) {
        d->s[i][0] += s->s[i][0];
        d->s[i][1] += s->s[i][1];
    }
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static inline uint32_t gbucket_of(uint64_t g) {
    if (g == 0) return 0;
    if (g == 1) return 1;
    return (g <= 3) ? (uint32_t)g : 4u;
}

static inline uint32_t stratum_of(uint32_t omega, bool is_prime) {
    if (omega == 1) return is_prime ? GD_S_PRIME : GD_S_PPOW;
    if (omega == 2) return GD_S_W2;
    if (omega == 3) return GD_S_W3;
    if (omega == 4) return GD_S_W4;
    if (omega == 5) return GD_S_W5;
    return GD_S_W6P;
}

/*
 * Count one contiguous sub-range [a, b] (inclusive) into `out`.
 *
 * The sub-range is private to one thread, so no synchronisation is required anywhere.
 */
static int count_subrange(uint64_t a, uint64_t b, Acc *out) {
    uint32_t len = (uint32_t)(b - a + 1);
    uint64_t n_lo = a + 1;
    uint64_t n_hi = b + 1;

    uint32_t *rem = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    uint64_t *g   = (uint64_t *)malloc((size_t)len * sizeof(uint64_t));
    uint32_t *om  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    uint32_t *fp  = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    if (!rem || !g || !om || !fp) {
        free(rem); free(g); free(om); free(fp);
        return -2;
    }

    for (uint32_t j = 0; j < len; j++) {
        rem[j] = (uint32_t)(n_lo + j);
        g[j]   = 0;
        om[j]  = 0;
        fp[j]  = 0;
    }

    /* Walk the multiples of every base prime p <= sqrt(n_hi) inside [n_lo, n_hi]. */
    for (uint32_t pi = 0; pi < g_nprimes; pi++) {
        uint64_t p = g_primes[pi];
        if (p * p > n_hi) break;

        uint64_t start = ((n_lo + p - 1) / p) * p;
        for (uint64_t v = start; v <= n_hi; v += p) {
            uint32_t j = (uint32_t)(v - n_lo);
            if (rem[j] % p != 0) continue;         /* already divided out via a smaller prime */
            while (rem[j] % p == 0) rem[j] /= (uint32_t)p;

            uint64_t m = a + (uint64_t)j;
            uint64_t vp = vp_digitsum(m, p);

            if (om[j] == 0) { g[j] = vp; fp[j] = (uint32_t)p; }
            else            { g[j] = gcd64(g[j], vp); }
            om[j]++;
        }
    }

    /* Whatever remains above 1 is a single prime factor: every smaller one is gone. */
    for (uint32_t j = 0; j < len; j++) {
        uint64_t m = a + (uint64_t)j;
        if (rem[j] > 1) {
            uint64_t q = rem[j];
            uint64_t vp = vp_digitsum(m, q);
            if (om[j] == 0) { g[j] = vp; fp[j] = (uint32_t)q; }
            else            { g[j] = gcd64(g[j], vp); }
            om[j]++;
            rem[j] = 1;
        }

        uint32_t omega = om[j];
        bool is_prime = (omega == 1) && ((uint64_t)fp[j] == (m + 1));

        out->g[gbucket_of(g[j])]++;
        uint32_t st = stratum_of(omega, is_prime);
        if (g[j] == 1) out->s[st][0]++;
        else           out->s[st][1]++;
    }

    free(rem); free(g); free(om); free(fp);
    return 0;
}

/*
 * gd_scan
 * --------
 *   x_max       : scan m in [1, x_max]
 *   checkpoints : strictly increasing, all <= x_max
 *   num_cp      : number of checkpoints
 *   out_cp      : num_cp * GD_GBUCKETS     exact prefix counts for G = 0,1,2,3,>=4
 *   out_stratum : num_cp * GD_STRATA * 2   exact prefix counts per stratum
 *   out_total   : GD_GBUCKETS totals over all of [1, x_max]
 * Returns 0 on success, -1 on bad arguments, -2 on allocation failure.
 */
EXPORT int32_t gd_scan(
    uint64_t x_max,
    const uint64_t *checkpoints,
    int32_t num_cp,
    uint64_t *out_cp,
    uint64_t *out_stratum,
    uint64_t *out_total
) {
    if (x_max < 1 || num_cp < 1 || !checkpoints || !out_cp || !out_stratum) return -1;
    for (int32_t i = 0; i < num_cp; i++) {
        if (checkpoints[i] < 1 || checkpoints[i] > x_max) return -1;
        if (i > 0 && checkpoints[i] <= checkpoints[i - 1]) return -1;
    }
    if (g_nprimes == 0) return -1;

    Acc total;
    acc_zero(&total);

    uint64_t seg_start = 1;

    for (int32_t ci = 0; ci < num_cp; ci++) {
        uint64_t seg_end = checkpoints[ci];

        for (uint64_t lo = seg_start; lo <= seg_end; lo += GD_BLOCK) {
            uint64_t hi = lo + GD_BLOCK - 1;
            if (hi > seg_end) hi = seg_end;
            uint32_t span = (uint32_t)(hi - lo + 1);

            int32_t fail = 0;

            #pragma omp parallel
            {
                int tid = 0, nth = 1;
                #ifdef _OPENMP
                tid = omp_get_thread_num();
                nth = omp_get_num_threads();
                #endif

                uint32_t chunk = span / (uint32_t)nth + 1u;
                uint64_t a = lo + (uint64_t)((uint64_t)tid * (uint64_t)chunk);
                uint64_t b = a + chunk - 1;
                if (b > hi) b = hi;

                Acc local;
                acc_zero(&local);

                if (a <= hi && a <= b) {
                    if (count_subrange(a, b, &local) != 0) {
                        #pragma omp critical
                        { fail = 1; }
                    }
                }

                #pragma omp critical
                { acc_add(&total, &local); }
            }

            if (fail) return -2;
        }

        {
            size_t cbase = (size_t)ci * GD_GBUCKETS;
            for (int i = 0; i < GD_GBUCKETS; i++) out_cp[cbase + i] = total.g[i];
            size_t sbase = (size_t)ci * GD_STRATA * 2;
            for (int i = 0; i < GD_STRATA; i++) {
                out_stratum[sbase + i * 2 + 0] = total.s[i][0];
                out_stratum[sbase + i * 2 + 1] = total.s[i][1];
            }
        }
        seg_start = seg_end + 1;
    }

    if (out_total) for (int i = 0; i < GD_GBUCKETS; i++) out_total[i] = total.g[i];
    return 0;
}

/* ------------------------------------------------------------------ */
/* Smallest examples, computed serially so the answer is deterministic  */
/* ------------------------------------------------------------------ */

/* Layout of one example row as uint64 words, written flat for a simple ctypes view:
 *   word 0        : m
 *   word 1        : G(m)
 *   word 2        : n = m + 1
 *   word 3        : omega(n)
 *   words 4..      : (prime, exponent) pairs, terminated by a zero prime
 * Each row occupies GD_ROW_WORDS words. */
#define GD_ROW_WORDS  (4 + 2 * GD_MAXFAC + 1)

/*
 * gd_first_examples
 * -----------------
 *   x_max    : search m in [1, x_max]
 *   out_rows : capacity ex_cap * GD_ROW_WORDS uint64 words
 *   ex_cap   : requested number of examples
 *   out_n    : number actually found
 *
 * Returns the smallest m in increasing order with omega(m+1) >= 2 and G(m) > 1.
 * Verified against an independent Python scan in the driver.
 */
EXPORT int32_t gd_first_examples(uint64_t x_max, uint64_t *out_rows, int32_t ex_cap,
                                 int32_t *out_count) {
    if (x_max < 1 || !out_rows || ex_cap < 0) return -1;
    if (g_nprimes == 0) return -1;

    int32_t found = 0;
    memset(out_rows, 0, (size_t)ex_cap * GD_ROW_WORDS * sizeof(uint64_t));

    /* Serial walk in BLOCK-sized segments, so memory stays flat. */
    for (uint64_t lo = 1; lo <= x_max && found < ex_cap; lo += GD_BLOCK) {
        uint64_t hi = lo + GD_BLOCK - 1;
        if (hi > x_max) hi = x_max;
        uint32_t span = (uint32_t)(hi - lo + 1);
        uint64_t n_lo = lo + 1;

        uint32_t *rem = (uint32_t *)malloc((size_t)span * sizeof(uint32_t));
        uint64_t *g   = (uint64_t *)malloc((size_t)span * sizeof(uint64_t));
        uint32_t *om  = (uint32_t *)malloc((size_t)span * sizeof(uint32_t));
        uint32_t *fp  = (uint32_t *)malloc((size_t)span * sizeof(uint32_t));
        if (!rem || !g || !om || !fp) {
            free(rem); free(g); free(om); free(fp);
            return -2;
        }

        for (uint32_t j = 0; j < span; j++) {
            rem[j] = (uint32_t)(n_lo + j);
            g[j] = 0; om[j] = 0; fp[j] = 0;
        }

        for (uint32_t pi = 0; pi < g_nprimes; pi++) {
            uint64_t p = g_primes[pi];
            if (p * p > n_lo + span - 1) break;
            uint64_t start = ((n_lo + p - 1) / p) * p;
            for (uint64_t v = start; v < n_lo + span; v += p) {
                uint32_t j = (uint32_t)(v - n_lo);
                if (rem[j] % p != 0) continue;
                while (rem[j] % p == 0) rem[j] /= (uint32_t)p;
                uint64_t m = lo + (uint64_t)j;
                uint64_t vp = vp_digitsum(m, p);
                if (om[j] == 0) { g[j] = vp; fp[j] = (uint32_t)p; }
                else            { g[j] = gcd64(g[j], vp); }
                om[j]++;
            }
        }

        for (uint32_t j = 0; j < span && found < ex_cap; j++) {
            uint64_t m = lo + (uint64_t)j;
            if (rem[j] > 1) {
                uint64_t q = rem[j];
                uint64_t vp = vp_digitsum(m, q);
                if (om[j] == 0) { g[j] = vp; fp[j] = (uint32_t)q; }
                else            { g[j] = gcd64(g[j], vp); }
                om[j]++;
                rem[j] = 1;
            }

            if (om[j] >= 2 && g[j] > 1) {
                uint64_t *row = out_rows + (size_t)found * GD_ROW_WORDS;
                row[0] = m;
                row[1] = g[j];
                row[2] = m + 1;
                row[3] = om[j];

                /* record the factorisation of n = m + 1 */
                uint64_t t = m + 1;
                int32_t k = 0;
                for (uint32_t pj = 0; pj < g_nprimes && t > 1 && k < GD_MAXFAC; pj++) {
                    uint32_t p = g_primes[pj];
                    if ((uint64_t)p * (uint64_t)p > t) break;
                    if (t % p == 0) {
                        uint32_t e2 = 0;
                        while (t % p == 0) { t /= p; e2++; }
                        row[4 + 2 * k] = p;
                        row[4 + 2 * k + 1] = e2;
                        k++;
                    }
                }
                if (t > 1 && k < GD_MAXFAC) {
                    row[4 + 2 * k] = (uint32_t)t;
                    row[4 + 2 * k + 1] = 1;
                    k++;
                }
                row[4 + 2 * k] = 0;   /* terminator */

                found++;
            }
        }

        free(rem); free(g); free(om); free(fp);
    }

    if (out_count) *out_count = found;
    return 0;
}
