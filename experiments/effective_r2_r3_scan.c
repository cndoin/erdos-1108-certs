/*
 * Deterministic Effective Scanner for Erdős Problem #1108 (r = 2 and r = 3, 2 <= n1 <= 10,000,000)
 *
 * Pure freestanding C11 (<stdint.h>, <stdbool.h>, <stddef.h>) so it compiles cleanly
 * into a temporary shared library (%TEMP%) with Lean's bundled Windows clang, MinGW gcc,
 * or Linux clang/gcc with zero binaries placed in the repository.
 *
 * Exact arithmetic guarantees:
 *   1. r = 2 scan:
 *      For each n1 in [2, max_n1], let p0 be the smallest prime > n1 / 2.
 *      Any powerful n1! + n2! (or n1! + n2! + n3!) must satisfy n2 in [n1 + 1, 2*p0 - 1].
 *      For each n2 in [n1 + 1, 2*p0 - 1], we find the smallest prime p2 in (n2/2, n1]
 *      such that p2 does not divide A2 = 1 + prod_{j=n1+1}^{n2} j (using exact modular
 *      integer arithmetic). If no such p2 exists, (n1, n2) is emitted as an r = 2 candidate.
 *      We also evaluate the one-step Chebyshev theta inequality:
 *          theta(n1) - theta(p0) > (2*p0 - 1 - n1) * ln(2*p0) + ln(2)
 *      and record all failing or near-boundary n1 for exact big-integer verification in Python.
 *
 *   2. r = 3 scan (excluding (n1, n2) in {(2,3), (4,5)} and pairs lacking p2):
 *      For each (n1, n2) with smallest non-dividing prime p2 in (n2/2, n1], any powerful
 *      n1! + n2! + n3! must satisfy n3 in [n2 + 1, 2*p2 - 1].
 *      - When p2 == p0 (overwhelming majority): n3 <= 2*p0 - 1, so p0 is the smallest prime
 *        in (n3/2, n1]. With P[k] = prod_{j=n1+1}^{n1+k} j mod p0, p0 | A3 iff
 *        1 + P[k2] + P[k3] == 0 (mod p0). We find all such collisions (via exact generation-
 *        stamped open-addressed hash table, cross-checked against pure nested loop mode)
 *        and verify every collision against all remaining primes q in (p0, n1] and (n1, n3].
 *      - When p2 > p0 (rare): we directly iterate over all n3 in [n2 + 1, 2*p2 - 1] and test
 *        all primes q in (n3/2, n1], falling back to all q <= n3 (mod q^2 via __uint128_t)
 *        whenever no prime in (n3/2, n1] eliminates the triple.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#define HT_SIZE 2048u
#define HT_MASK (HT_SIZE - 1u)
#define MAX_L_BUF 4096u

typedef struct {
    uint64_t total_n1;
    uint64_t total_r2_pairs;
    uint64_t total_r2_p0_div;
    uint64_t total_r2_p2_gt_p0;
    uint64_t total_r2_no_p2;

    uint64_t total_r3_triples_checked;
    uint64_t total_r3_p0_div;
    uint64_t total_r3_p2_gt_p0_triples;
    uint64_t total_r3_n3_ge_2n1;
    uint64_t total_r3_stage1_survivors;
    uint64_t total_r3_candidates;

    uint64_t theta_fail_count;
    uint32_t theta_max_fail_n1;
    uint32_t theta_min_margin_n1;
    double   theta_min_margin_above;

    /* Max of 2*(p2 - n2/2) = 2*p2 - n2 across all valid (n1, n2) */
    uint32_t max_2p2_minus_n2;
    uint32_t max_2p2_minus_n2_n1;
    uint32_t max_2p2_minus_n2_n2;
    uint32_t max_2p2_minus_n2_p2;

    /* Same restricted to non-empty n3 interval (n2 + 1 <= 2*p2 - 1) */
    uint32_t max_2p2_minus_n2_ne;
    uint32_t max_2p2_minus_n2_ne_n1;
    uint32_t max_2p2_minus_n2_ne_n2;
    uint32_t max_2p2_minus_n2_ne_p2;

    /* Max of (2*p2 - 1 - n1) across all valid (n1, n2) */
    uint32_t max_n3_minus_n1;
    uint32_t max_n3_minus_n1_n1;
    uint32_t max_n3_minus_n1_n2;
    uint32_t max_n3_minus_n1_p2;

    /* Same restricted to non-empty n3 interval (n2 + 1 <= 2*p2 - 1) */
    uint32_t max_n3_minus_n1_ne;
    uint32_t max_n3_minus_n1_ne_n1;
    uint32_t max_n3_minus_n1_ne_n2;
    uint32_t max_n3_minus_n1_ne_p2;

    /* Max of 2*p2 - n2 specifically when p2 > p0 */
    uint32_t max_p2_gt_p0_2diff;
    uint32_t max_p2_gt_p0_n1;
    uint32_t max_p2_gt_p0_n2;
    uint32_t max_p2_gt_p0_p2;

    /* Window [win_lo, win_hi] stats (e.g. [8,000,000, 10,000,000]) */
    uint64_t win_r2_pairs;
    uint64_t win_r3_triples;
    uint32_t win_max_2p2_minus_n2;
    uint32_t win_max_2p2_minus_n2_n1;
    uint32_t win_max_2p2_minus_n2_n2;
    uint32_t win_max_2p2_minus_n2_p2;
    uint32_t win_max_n3_minus_n1;
    uint32_t win_max_n3_minus_n1_n1;
    uint32_t win_max_n3_minus_n1_n2;
    uint32_t win_max_n3_minus_n1_p2;

    uint32_t max_L_seen;
    uint32_t r2_cand_count;
    uint32_t r3_stage1_count;
    uint32_t theta_near_count;
    uint32_t overflow_flags; /* bit 0: r2_cand, bit 1: r3_stage1, bit 2: theta_near, bit 3: L_buf */
} ScanStats;

typedef struct {
    uint32_t n1;
    uint32_t n2;
} R2Cand;

typedef struct {
    uint32_t n1;
    uint32_t n2;
    uint32_t n3;
    uint32_t p2;
    uint32_t elim_q; /* 0 = no q <= n3 with v_q = 1; 0xFFFFFFFF = n3 > sieve_limit (verify in Python) */
} R3Stage1;

/* Simple sieve of Eratosthenes up to limit */
EXPORT int32_t sieve_primes(
    uint32_t limit,
    uint8_t *is_comp,
    uint32_t *primes,
    uint32_t *out_n_primes
) {
    if (limit < 2 || !is_comp || !primes || !out_n_primes) return -1;
    for (uint32_t i = 0; i <= limit; i++) is_comp[i] = 0;
    is_comp[0] = 1;
    is_comp[1] = 1;
    for (uint32_t i = 2; (uint64_t)i * i <= limit; i++) {
        if (!is_comp[i]) {
            for (uint32_t j = i * i; j <= limit; j += i) {
                is_comp[j] = 1;
            }
        }
    }
    uint32_t cnt = 0;
    for (uint32_t i = 2; i <= limit; i++) {
        if (!is_comp[i]) {
            primes[cnt++] = i;
        }
    }
    *out_n_primes = cnt;
    return 0;
}

/* Binary search: smallest index idx in [0, hi) with primes[idx] > val */
static inline uint32_t first_prime_gt(const uint32_t *primes, uint32_t hi, uint32_t val) {
    uint32_t lo = 0;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (primes[mid] <= val) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

/*
 * Given a triple (n1, n2, n3) that has NO prime q in (n3/2, n1] with q nmid A3,
 * check all primes q in (n1, n3] for v_q(A3) == 1 (i.e. A3 == 0 mod q and A3 != 0 mod q^2).
 * Returns eliminating prime q if found, 0 if none found, or 0xFFFFFFFF if n3 exceeds sieve limit.
 */
static uint32_t check_primes_gt_n1(
    uint32_t n1,
    uint32_t n2,
    uint32_t n3,
    const uint32_t *primes,
    uint32_t n_primes,
    uint32_t cnt_le_n1
) {
    if (n3 > primes[n_primes - 1]) {
        return 0xFFFFFFFFu;
    }
    /* Note: for n1 < q <= n2, q divides both products so A3 == 1 (mod q), never 0 mod q.
       Still start from cnt_le_n1 or first prime > n2; starting at first prime > n2 is exact. */
    uint32_t idx = cnt_le_n1;
    while (idx < n_primes && primes[idx] <= n2) idx++;

    for (; idx < n_primes && primes[idx] <= n3; idx++) {
        uint64_t q = primes[idx];
        /* First check A3 == 0 mod q. Since q > n2 and q <= n3, q divides prod_{n1+1..n3},
           so A3 == 1 + prod_{n1+1..n2} j (mod q). */
        uint64_t prod2 = 1;
        for (uint32_t j = n1 + 1; j <= n2; j++) {
            prod2 = (prod2 * (j % q)) % q;
        }
        if ((1 + prod2) % q != 0) continue;

        /* q divides A3! Check if q^2 divides A3 using __uint128_t */
        uint64_t q2 = q * q;
        __uint128_t p2_q2 = 1;
        for (uint32_t j = n1 + 1; j <= n2; j++) {
            p2_q2 = (p2_q2 * j) % q2;
        }
        __uint128_t p3_q2 = p2_q2;
        for (uint32_t j = n2 + 1; j <= n3; j++) {
            p3_q2 = (p3_q2 * j) % q2;
            if (p3_q2 == 0) break;
        }
        uint64_t a3_q2 = (uint64_t)((1 + p2_q2 + p3_q2) % q2);
        if (a3_q2 != 0) {
            return (uint32_t)q; /* v_q(A3) == 1 */
        }
    }
    return 0;
}

static inline void record_r3_stage1(
    uint32_t n1,
    uint32_t n2,
    uint32_t n3,
    uint32_t p2,
    uint32_t elim_q,
    ScanStats *stats,
    R3Stage1 *r3_stage1_buf,
    uint32_t r3_stage1_cap
) {
    stats->total_r3_stage1_survivors++;
    if (elim_q == 0 || elim_q == 0xFFFFFFFFu) {
        stats->total_r3_candidates++;
    }
    if (stats->r3_stage1_count < r3_stage1_cap) {
        R3Stage1 *slot = &r3_stage1_buf[stats->r3_stage1_count++];
        slot->n1 = n1;
        slot->n2 = n2;
        slot->n3 = n3;
        slot->p2 = p2;
        slot->elim_q = elim_q;
    } else {
        stats->overflow_flags |= 2u;
    }
}

/* Check triple (n1, n2, n3) when p0 | A3 and n3 <= 2*p0 - 1 (so remaining primes in (n3/2, n1] are primes[idx_p0+1 .. cnt_le_n1-1]) */
static void check_r3_triple_after_p0(
    uint32_t n1,
    uint32_t n2,
    uint32_t n3,
    uint32_t p0,
    uint32_t idx_p0,
    uint32_t cnt_le_n1,
    const uint32_t *primes,
    uint32_t n_primes,
    ScanStats *stats,
    R3Stage1 *r3_stage1_buf,
    uint32_t r3_stage1_cap
) {
    for (uint32_t idx = idx_p0 + 1; idx < cnt_le_n1; idx++) {
        uint64_t q = primes[idx];
        uint64_t prod2 = 1;
        for (uint32_t j = n1 + 1; j <= n2; j++) {
            prod2 = (prod2 * (j % q)) % q;
        }
        uint64_t prod3 = prod2;
        for (uint32_t j = n2 + 1; j <= n3; j++) {
            prod3 = (prod3 * (j % q)) % q;
        }
        if ((1 + prod2 + prod3) % q != 0) {
            return; /* Eliminated by p3 = q in (n3/2, n1] */
        }
    }
    /* No prime in (n3/2, n1] eliminated this triple! Check primes in (n1, n3]. */
    uint32_t elim_q = check_primes_gt_n1(n1, n2, n3, primes, n_primes, cnt_le_n1);
    record_r3_stage1(n1, n2, n3, p0, elim_q, stats, r3_stage1_buf, r3_stage1_cap);
}

/* Full check for a triple (n1, n2, n3) when p2 > p0 */
static void check_r3_triple_full(
    uint32_t n1,
    uint32_t n2,
    uint32_t n3,
    uint32_t p2,
    uint32_t cnt_le_n1,
    const uint32_t *primes,
    uint32_t n_primes,
    ScanStats *stats,
    R3Stage1 *r3_stage1_buf,
    uint32_t r3_stage1_cap
) {
    uint32_t idx_start = first_prime_gt(primes, cnt_le_n1, n3 >> 1);
    for (uint32_t idx = idx_start; idx < cnt_le_n1; idx++) {
        uint64_t q = primes[idx];
        uint64_t prod2 = 1;
        for (uint32_t j = n1 + 1; j <= n2; j++) {
            prod2 = (prod2 * (j % q)) % q;
        }
        uint64_t prod3 = prod2;
        for (uint32_t j = n2 + 1; j <= n3; j++) {
            prod3 = (prod3 * (j % q)) % q;
        }
        if ((1 + prod2 + prod3) % q != 0) {
            return; /* Eliminated by p3 = q in (n3/2, n1] */
        }
    }
    /* Check primes in (n1, n3] */
    uint32_t elim_q = check_primes_gt_n1(n1, n2, n3, primes, n_primes, cnt_le_n1);
    record_r3_stage1(n1, n2, n3, p2, elim_q, stats, r3_stage1_buf, r3_stage1_cap);
}

static inline void update_max_stats(
    uint32_t n1,
    uint32_t n2,
    uint32_t p2,
    uint32_t win_lo,
    uint32_t win_hi,
    ScanStats *stats
) {
    uint32_t diff2 = 2u * p2 - n2;          /* exact 2*(p2 - n2/2) */
    uint32_t n3_max = 2u * p2 - 1u;
    uint32_t bound_n3 = n3_max - n1;        /* upper bound on (n3 - n1) */

    if (diff2 > stats->max_2p2_minus_n2) {
        stats->max_2p2_minus_n2 = diff2;
        stats->max_2p2_minus_n2_n1 = n1;
        stats->max_2p2_minus_n2_n2 = n2;
        stats->max_2p2_minus_n2_p2 = p2;
    }
    if (bound_n3 > stats->max_n3_minus_n1) {
        stats->max_n3_minus_n1 = bound_n3;
        stats->max_n3_minus_n1_n1 = n1;
        stats->max_n3_minus_n1_n2 = n2;
        stats->max_n3_minus_n1_p2 = p2;
    }
    if (n2 + 1u <= n3_max) {
        if (diff2 > stats->max_2p2_minus_n2_ne) {
            stats->max_2p2_minus_n2_ne = diff2;
            stats->max_2p2_minus_n2_ne_n1 = n1;
            stats->max_2p2_minus_n2_ne_n2 = n2;
            stats->max_2p2_minus_n2_ne_p2 = p2;
        }
        if (bound_n3 > stats->max_n3_minus_n1_ne) {
            stats->max_n3_minus_n1_ne = bound_n3;
            stats->max_n3_minus_n1_ne_n1 = n1;
            stats->max_n3_minus_n1_ne_n2 = n2;
            stats->max_n3_minus_n1_ne_p2 = p2;
        }
    }
    if (n1 >= win_lo && n1 <= win_hi) {
        if (diff2 > stats->win_max_2p2_minus_n2) {
            stats->win_max_2p2_minus_n2 = diff2;
            stats->win_max_2p2_minus_n2_n1 = n1;
            stats->win_max_2p2_minus_n2_n2 = n2;
            stats->win_max_2p2_minus_n2_p2 = p2;
        }
        if (bound_n3 > stats->win_max_n3_minus_n1) {
            stats->win_max_n3_minus_n1 = bound_n3;
            stats->win_max_n3_minus_n1_n1 = n1;
            stats->win_max_n3_minus_n1_n2 = n2;
            stats->win_max_n3_minus_n1_p2 = p2;
        }
    }
}

EXPORT int32_t run_effective_scan(
    uint32_t max_n1,
    uint32_t win_lo,
    uint32_t win_hi,
    const uint32_t *primes,
    uint32_t n_primes,
    const double *theta_prefix,
    const double *log_primes,
    double ln2,
    int32_t use_hash,
    ScanStats *stats,
    R2Cand *r2_cand_buf,
    uint32_t r2_cand_cap,
    R3Stage1 *r3_stage1_buf,
    uint32_t r3_stage1_cap,
    uint32_t *theta_near_buf,
    uint32_t theta_near_cap
) {
    if (max_n1 < 2 || !primes || n_primes < 4 || !theta_prefix || !log_primes || !stats) {
        return -1;
    }
    if (primes[n_primes - 1] <= max_n1) {
        return -2;
    }

    /* Zero-initialize stats */
    uint8_t *sb = (uint8_t *)stats;
    for (size_t i = 0; i < sizeof(ScanStats); i++) sb[i] = 0;
    stats->theta_min_margin_above = 1e300;

    uint32_t P[MAX_L_BUF];
    uint8_t is_p2_eq_p0[MAX_L_BUF];

    uint32_t ht_stamp[HT_SIZE];
    uint32_t ht_key[HT_SIZE];
    uint32_t ht_idx[HT_SIZE];
    for (uint32_t i = 0; i < HT_SIZE; i++) ht_stamp[i] = 0;
    uint32_t gen = 0;

    uint32_t idx_p0 = 0;    /* smallest index with primes[idx_p0] > n1 / 2 */
    uint32_t cnt_le_n1 = 0; /* count of primes <= n1 */

    for (uint32_t n1 = 2; n1 <= max_n1; n1++) {
        stats->total_n1++;

        uint32_t half_n1 = n1 >> 1;
        while (primes[idx_p0] <= half_n1) idx_p0++;
        while (primes[cnt_le_n1] <= n1) cnt_le_n1++;

        uint32_t p0 = primes[idx_p0];
        uint32_t L = 2u * p0 - 1u - n1; /* number of n2 values in [n1 + 1, 2*p0 - 1] */
        if (L > stats->max_L_seen) stats->max_L_seen = L;

        /* 1. Evaluate one-step theta inequality:
              theta(n1) - theta(p0) > (2*p0 - 1 - n1) * ln(2*p0) + ln(2) */
        double lhs = theta_prefix[cnt_le_n1] - theta_prefix[idx_p0 + 1u];
        double rhs = (double)L * (ln2 + log_primes[idx_p0]) + ln2;
        double margin = lhs - rhs;
        if (margin <= 0.0) {
            stats->theta_fail_count++;
            stats->theta_max_fail_n1 = n1;
            stats->theta_min_margin_above = 1e300; /* reset min margin strictly above last failure */
            stats->theta_min_margin_n1 = 0;
        } else {
            if (margin < stats->theta_min_margin_above) {
                stats->theta_min_margin_above = margin;
                stats->theta_min_margin_n1 = n1;
            }
        }
        if (margin <= 50.0) {
            if (stats->theta_near_count < theta_near_cap) {
                theta_near_buf[stats->theta_near_count++] = n1;
            } else {
                stats->overflow_flags |= 4u;
            }
        }

        if (L == 0) continue;
        if (L >= MAX_L_BUF) {
            stats->overflow_flags |= 8u;
            return -3;
        }

        /* 2. Exact r = 2 scan across n2 in [n1 + 1, 2*p0 - 1] */
        uint64_t prod = 1;
        uint32_t p0_minus_1 = p0 - 1u;
        for (uint32_t k = 1; k <= L; k++) {
            uint32_t j = n1 + k;
            /* Since p0 <= n1 < j <= 2*p0 - 1, j % p0 == j - p0 exactly */
            uint32_t jm = j - p0;
            prod = (prod * jm) % p0;
            uint32_t pk = (uint32_t)prod;
            P[k] = pk;

            stats->total_r2_pairs++;
            if (n1 >= win_lo && n1 <= win_hi) stats->win_r2_pairs++;
            uint32_t n2 = j;

            if (pk != p0_minus_1) {
                /* Smallest non-dividing prime in (n2/2, n1] is p2 = p0 */
                is_p2_eq_p0[k] = 1;
                if (!((n1 == 2u && n2 == 3u) || (n1 == 4u && n2 == 5u))) {
                    update_max_stats(n1, n2, p0, win_lo, win_hi, stats);
                    stats->total_r3_triples_checked += (uint64_t)(L - k);
                    if (n1 >= win_lo && n1 <= win_hi) stats->win_r3_triples += (uint64_t)(L - k);
                }
            } else {
                /* Rare case: p0 | A2. Search remaining primes q in (p0, n1] */
                is_p2_eq_p0[k] = 0;
                stats->total_r2_p0_div++;

                uint32_t found_p2 = 0;
                for (uint32_t idx = idx_p0 + 1u; idx < cnt_le_n1; idx++) {
                    uint64_t q = primes[idx];
                    uint64_t pq = 1;
                    for (uint32_t jj = n1 + 1u; jj <= n2; jj++) {
                        pq = (pq * (jj % q)) % q;
                    }
                    if ((1u + pq) % q != 0) {
                        found_p2 = (uint32_t)q;
                        break;
                    }
                }

                if (found_p2 == 0) {
                    /* r = 2 candidate: no prime in (n2/2, n1] fails to divide A2 */
                    stats->total_r2_no_p2++;
                    if (stats->r2_cand_count < r2_cand_cap) {
                        r2_cand_buf[stats->r2_cand_count].n1 = n1;
                        r2_cand_buf[stats->r2_cand_count].n2 = n2;
                        stats->r2_cand_count++;
                    } else {
                        stats->overflow_flags |= 1u;
                    }
                } else {
                    stats->total_r2_p2_gt_p0++;
                    if (!((n1 == 2u && n2 == 3u) || (n1 == 4u && n2 == 5u))) {
                        update_max_stats(n1, n2, found_p2, win_lo, win_hi, stats);
                        uint32_t diff2 = 2u * found_p2 - n2;
                        if (diff2 > stats->max_p2_gt_p0_2diff) {
                            stats->max_p2_gt_p0_2diff = diff2;
                            stats->max_p2_gt_p0_n1 = n1;
                            stats->max_p2_gt_p0_n2 = n2;
                            stats->max_p2_gt_p0_p2 = found_p2;
                        }
                        /* Direct r = 3 scan for n3 in [n2 + 1, 2*found_p2 - 1] */
                        uint32_t n3_hi = 2u * found_p2 - 1u;
                        for (uint32_t n3 = n2 + 1u; n3 <= n3_hi; n3++) {
                            stats->total_r3_triples_checked++;
                            stats->total_r3_p2_gt_p0_triples++;
                            if (n1 >= win_lo && n1 <= win_hi) stats->win_r3_triples++;
                            if (n3 >= 2u * n1) {
                                stats->total_r3_n3_ge_2n1++;
                            }
                            check_r3_triple_full(
                                n1, n2, n3, found_p2, cnt_le_n1, primes, n_primes,
                                stats, r3_stage1_buf, r3_stage1_cap
                            );
                        }
                    }
                }
            }
        }

        /* 3. Exact r = 3 scan for all pairs (k2, k3) with 1 <= k2 < k3 <= L and p2(k2) == p0 */
        if (L >= 2u) {
            if (!use_hash || L <= 16u || L >= 1024u) {
                for (uint32_t k2 = 1u; k2 < L; k2++) {
                    if (!is_p2_eq_p0[k2]) continue;
                    uint32_t need3 = p0_minus_1 - P[k2];
                    for (uint32_t k3 = k2 + 1u; k3 <= L; k3++) {
                        if (P[k3] == need3) {
                            stats->total_r3_p0_div++;
                            uint32_t n3 = n1 + k3;
                            if (n3 >= 2u * n1) stats->total_r3_n3_ge_2n1++;
                            check_r3_triple_after_p0(
                                n1, n1 + k2, n3, p0, idx_p0, cnt_le_n1, primes, n_primes,
                                stats, r3_stage1_buf, r3_stage1_cap
                            );
                        }
                    }
                }
            } else {
                gen++;
                if (gen == 0u) {
                    for (uint32_t i = 0; i < HT_SIZE; i++) ht_stamp[i] = 0;
                    gen = 1u;
                }
                for (uint32_t k3 = 1u; k3 <= L; k3++) {
                    if (k3 >= 2u) {
                        uint32_t need2 = p0_minus_1 - P[k3];
                        if (need2 > 0u) {
                            uint32_t h = ((need2 * 2654435761u) >> 21) & HT_MASK;
                            while (ht_stamp[h] == gen) {
                                if (ht_key[h] == need2) {
                                    uint32_t k2 = ht_idx[h];
                                    stats->total_r3_p0_div++;
                                    uint32_t n3 = n1 + k3;
                                    if (n3 >= 2u * n1) stats->total_r3_n3_ge_2n1++;
                                    check_r3_triple_after_p0(
                                        n1, n1 + k2, n3, p0, idx_p0, cnt_le_n1, primes, n_primes,
                                        stats, r3_stage1_buf, r3_stage1_cap
                                    );
                                }
                                h = (h + 1u) & HT_MASK;
                            }
                        }
                    }
                    if (is_p2_eq_p0[k3]) {
                        uint32_t v = P[k3];
                        uint32_t h = ((v * 2654435761u) >> 21) & HT_MASK;
                        while (ht_stamp[h] == gen) {
                            h = (h + 1u) & HT_MASK;
                        }
                        ht_stamp[h] = gen;
                        ht_key[h] = v;
                        ht_idx[h] = k3;
                    }
                }
            }
        }
    }

    return 0;
}
