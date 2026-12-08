/*
 * Exact O(X log log X) Density Scanner for Erdős Problem #1108 (Paper v2, up to X = 10^8)
 * Uses pure integer arithmetic only (zero floating-point comparisons).
 * Uses only freestanding C11 headers (<stdint.h>, <stdbool.h>, <stddef.h>) so it
 * compiles identically with Lean's bundled Windows clang, MinGW gcc, or Linux clang/gcc.
 *
 * For each m in [1, max_x], factors M = m + 1 via linear smallest-prime-factor (SPF) sieve
 * and accumulates exact counts for 7 metrics at every requested checkpoint:
 *   metric 0: F_2 (m + 1 = a * p, p prime, 1 <= a < p, 2 nmid (a - 1))
 *   metric 1: F_3 (m + 1 = a * p, p prime, 1 <= a < p, 3 nmid (a - 1))
 *   metric 2: F_5 (m + 1 = a * p, p prime, 1 <= a < p, 5 nmid (a - 1))
 *   metric 3: any_odd_vp (exists prime p | (m + 1) with v_p(m!) odd -> all locked square exclusions)
 *   metric 4: gcd_eq_one (gcd_{p | (m + 1)} v_p(m!) == 1 -> all locked perfect-power exclusions)
 *   metric 5: two_adic_odd (E_2: 2 | (m + 1) and v_2(m!) odd, cross-checked against m odd & popcount(m) even)
 *   metric 6: f2_union_e2 (exact union F_2 U E_2 of the two proved positive-density square exclusion families)
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#define NUM_METRICS 7

static inline uint32_t gcd32(uint32_t a, uint32_t b) {
    while (b != 0) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Exact Legendre formula: v_p(m!) = sum_{j >= 1} floor(m / p^j), pure integer arithmetic */
static inline uint32_t legendre_vp(uint32_t m, uint32_t p) {
    uint32_t s = 0;
    uint32_t q = m / p;
    while (q > 0) {
        s += q;
        q /= p;
    }
    return s;
}

/*
 * Build linear SPF sieve in caller-supplied buffers:
 *   spf         : length >= max_x + 2
 *   primes      : length >= pi(max_x + 1) + 16
 *   checkpoints : strictly increasing array of checkpoint X values, length num_cp, last == max_x
 *   out_counts  : length num_cp * 7 (7 uint64_t counts per checkpoint)
 * Returns 0 on success, -1 on invalid args, -2 if popcount cross-check fails.
 */
EXPORT int32_t run_density_scan(
    uint32_t max_x,
    uint32_t *spf,
    uint32_t *primes,
    const uint32_t *checkpoints,
    int32_t num_cp,
    uint64_t *out_counts
) {
    if (max_x < 1 || num_cp < 1 || !spf || !primes || !checkpoints || !out_counts) {
        return -1;
    }
    for (int32_t i = 0; i < num_cp; i++) {
        if (checkpoints[i] < 1 || checkpoints[i] > max_x) return -1;
        if (i > 0 && checkpoints[i] <= checkpoints[i - 1]) return -1;
    }

    uint32_t limit = max_x + 1;

    /* 1. Linear Euler SPF sieve up to limit = max_x + 1: O(limit) time */
    for (uint32_t i = 0; i <= limit; i++) {
        spf[i] = 0;
    }
    uint32_t n_primes = 0;
    for (uint32_t i = 2; i <= limit; i++) {
        if (spf[i] == 0) {
            spf[i] = i;
            primes[n_primes++] = i;
        }
        uint32_t si = spf[i];
        for (uint32_t j = 0; j < n_primes; j++) {
            uint32_t p = primes[j];
            if (p > si) break;
            uint64_t prod = (uint64_t)i * (uint64_t)p;
            if (prod > (uint64_t)limit) break;
            spf[(uint32_t)prod] = p;
        }
    }

    /* 2. Exact scan over m = 1 .. max_x */
    uint64_t c_f2 = 0;
    uint64_t c_f3 = 0;
    uint64_t c_f5 = 0;
    uint64_t c_odd_vp = 0;
    uint64_t c_gcd1 = 0;
    uint64_t c_2adic = 0;
    uint64_t c_f2_union_e2 = 0;

    int32_t cp_idx = 0;
    uint32_t next_cp = checkpoints[0];

    for (uint32_t m = 1; m <= max_x; m++) {
        uint32_t M = m + 1;
        uint32_t tmp = M;
        uint32_t p_max = 0;
        uint32_t g = 0;
        bool has_odd = false;
        bool two_odd = false;

        /* Iterate over all distinct prime factors p of M = m + 1 */
        while (tmp > 1) {
            uint32_t p = spf[tmp];
            while (tmp % p == 0) {
                tmp /= p;
            }
            if (p > p_max) p_max = p;

            uint32_t vp = legendre_vp(m, p);
            if (vp & 1U) {
                has_odd = true;
                if (p == 2U) two_odd = true;
            }
            g = gcd32(g, vp);
        }

        /* Exact cross-check for E_2: (2 | m+1 and v_2(m!) odd) <=> (m odd and s_2(m) even) */
        bool pop_check = ((m & 1U) == 1U) && ((__builtin_popcount(m) & 1) == 0);
        if (two_odd != pop_check) {
            return -2;
        }

        /* Families F_k: m + 1 = a * p with p prime and 1 <= a < p <=> a = (m+1)/p_max < p_max */
        uint32_t a = M / p_max;
        bool in_f2 = false;
        if (a >= 1U && a < p_max) {
            uint32_t am1 = a - 1U;
            if ((am1 % 2U) != 0U) {
                in_f2 = true;
                c_f2++;
            }
            if ((am1 % 3U) != 0U) c_f3++;
            if ((am1 % 5U) != 0U) c_f5++;
        }

        if (has_odd) c_odd_vp++;
        if (g == 1U) c_gcd1++;
        if (two_odd) c_2adic++;
        if (in_f2 || two_odd) c_f2_union_e2++;

        if (m == next_cp) {
            uint64_t *dst = out_counts + (size_t)cp_idx * NUM_METRICS;
            dst[0] = c_f2;
            dst[1] = c_f3;
            dst[2] = c_f5;
            dst[3] = c_odd_vp;
            dst[4] = c_gcd1;
            dst[5] = c_2adic;
            dst[6] = c_f2_union_e2;
            cp_idx++;
            if (cp_idx < num_cp) {
                next_cp = checkpoints[cp_idx];
            } else {
                break;
            }
        }
    }

    return 0;
}
