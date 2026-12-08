/*
 * Native C Core v3.2 (Release Candidate) for Erdős Problem #1108
 * Compiled with clang -O3 -march=native -shared to hunt_1108_core.dll
 *
 * v3.2 Audit Upgrades:
 * 1. Truly thread-safe `init_all()` guarded by C11 atomic_flag spinlock + acquire/release
 *    TABLES_READY flag; concurrent callers never race or rewrite LEAF_PRIMES / tables.
 * 2. Exact DFS tree-conservation counters exported in stats[]:
 *      stats[0] = nodes_visited
 *      stats[1] = nodes_pruned
 *      stats[2] = leaves_checked
 *      stats[3] = out_cnt (survivors emitted to Python)
 *      stats[4] = leaves_provably_rejected_in_c
 *      stats[5] = nodes_forced   (single-child prefix-spine steps)
 *      stats[6] = nodes_branched (two-child internal branching steps)
 *    Enables strict mathematical conservation assertions on every single N:
 *      nodes_visited == nodes_pruned + leaves_checked + nodes_forced + nodes_branched
 *      nodes_visited == num_chunks + nodes_forced + 2 * nodes_branched
 *      leaves_checked == leaves_provably_rejected_in_c + out_cnt (Track 2)
 * 3. Track 2 upgraded to 100% deterministic factorization-free B = floor(S_N^(1/5)) engine:
 *    - Strips all primes p <= 5000 (fast early exit on v_p == 1).
 *    - Strips all primes 5000 < p <= B_N using packed 64-bit product chunks + hardware gcd64.
 *    - After stripping all primes <= B_N = floor(S_N^(1/5)), every remaining prime factor
 *      satisfies q > B_N => q^5 > S_N >= X, so the cofactor R is powerful IFF R is a
 *      perfect square or perfect cube (verified with overflow-free isqrt_u128 / icbrt_u128).
 *    - Zero Pollard-rho, zero probabilistic Miller-Rabin, zero SymPy bottlenecks!
 */
#ifdef _WIN32
#define ERDOS_EXPORT __declspec(dllexport)
#else
#define ERDOS_EXPORT __attribute__((visibility("default")))
#endif

#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdatomic.h>

typedef unsigned __int128 u128;

#define CORE_VERSION   321
#define MAX_N_TRACK1   60
#define MAX_N_TRACK2   33

#define ERR_OK          0
#define ERR_NOT_INIT   -1
#define ERR_BAD_N      -2
#define ERR_BAD_PREFIX -3
#define ERR_OVERFLOW   -4

/* Sieve all primes up to 1,600,000 (covers B_N = floor(S_N^(1/5)) completely for N <= 29!) */
#define PRIME_SIEVE_MAX 1600000
#define MAX_ALL_PRIMES  125000
#define SMALL_PRIME_CUT 5000
#define MAX_PROD_CHUNKS 45000

static atomic_flag INIT_LOCK = ATOMIC_FLAG_INIT;
static _Atomic int TABLES_READY = 0;

/* Primes <= 60 (17 primes) for Track 1 prefix locks */
#define NUM_LOCK_PRIMES 17
static const uint32_t LOCK_PRIMES[NUM_LOCK_PRIMES] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59
};
static uint64_t LOCK_Q[NUM_LOCK_PRIMES];
static uint32_t LOCK_A_MAX[NUM_LOCK_PRIMES];
static uint64_t FACT_MOD_LOCK[MAX_N_TRACK1 + 1][NUM_LOCK_PRIMES];

/* Residue lookup tables for primes < 300 */
static bool IS_QR_SMALL[300][300];
static bool IS_CR_SMALL[300][300];
static bool IS_R5_SMALL[300][300];

/* Packed CRT leaf-sieve primes for Squares (18 primes > 60 in 3 uint64_t buckets) */
static const uint32_t SQ_LEAF_P[3][6] = {
    {61, 67, 71, 73, 79, 83},
    {89, 97, 101, 103, 107, 109},
    {113, 127, 131, 137, 139, 149}
};
static uint64_t SQ_LEAF_M[3];
static uint64_t FACT_MOD_SQ_LEAF[MAX_N_TRACK1 + 1][3];

/* Packed CRT leaf-sieve primes for Cubes (12 primes == 1 mod 3, > 60) */
static const uint32_t CB_LEAF_P[2][6] = {
    {61, 67, 73, 79, 97, 103},
    {109, 127, 139, 151, 157, 163}
};
static uint64_t CB_LEAF_M[2];
static uint64_t FACT_MOD_CB_LEAF[MAX_N_TRACK1 + 1][2];

/* Packed CRT leaf-sieve primes for Fifths (12 primes == 1 mod 5, > 60) */
static const uint32_t R5_LEAF_P[2][6] = {
    {61, 71, 101, 131, 151, 181},
    {191, 211, 241, 251, 271, 281}
};
static uint64_t R5_LEAF_M[2];
static uint64_t FACT_MOD_R5_LEAF[MAX_N_TRACK1 + 1][2];

/* Track 2 exact 128-bit factorials, S_N = sum_{i=1}^N i!, and B_N = floor(S_N^(1/5)) */
static u128 FACTS_U128[MAX_N_TRACK2 + 2];
static u128 SUM_FACTS_U128[MAX_N_TRACK2 + 2];
static uint64_t B5_BOUND[MAX_N_TRACK2 + 2];

typedef struct {
    uint64_t prod;      /* exact product of ALL_PRIMES[start .. start+len-1] < 2^64 */
    uint32_t start;
    uint32_t max_prime;
    uint8_t  len;
} ProdChunk;

static uint8_t SIEVE_COMP[PRIME_SIEVE_MAX + 1];
static uint32_t ALL_PRIMES[MAX_ALL_PRIMES];
static int NUM_ALL_PRIMES = 0;
static int SMALL_PRIME_COUNT = 0;
static ProdChunk PROD_CHUNKS[MAX_PROD_CHUNKS];
static int NUM_PROD_CHUNKS = 0;

static inline uint64_t addmod64(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t s = a + b;
    return (s >= m) ? (s - m) : s;
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

/* Overflow-free exact 128-bit integer square root */
static u128 isqrt_u128(u128 n) {
    if (n < 2) return n;
    int bits = 0;
    uint64_t hi = (uint64_t)(n >> 64);
    if (hi != 0) bits = 128 - __builtin_clzll(hi);
    else bits = 64 - __builtin_clzll((uint64_t)n);
    u128 x = (u128)1 << ((bits + 1) / 2);
    while (true) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) return x;
        x = y;
    }
}

/* Overflow-free exact 128-bit integer cube root via division comparison */
static uint64_t icbrt_u128(u128 n) {
    if (n < 2) return (uint64_t)n;
    uint64_t lo = 1;
    uint64_t hi = 6981463658331ULL; /* floor((2^128 - 1)^(1/3)) */
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo + 1) >> 1);
        u128 mid2 = (u128)mid * (u128)mid;
        if ((u128)mid <= n / mid2) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

/* Overflow-free exact 128-bit integer 5th root */
static uint64_t i5rt_u128(u128 n) {
    if (n < 2) return (uint64_t)n;
    /* floor((2^128 - 1)^(1/5)) = 50859008 (50859008^5 < 2^128 < 50859009^5) */
    uint64_t lo = 1;
    uint64_t hi = 50859008ULL;
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo + 1) >> 1);
        u128 m = (u128)mid;
        u128 m2 = m * m;
        u128 m4 = m2 * m2; /* <= 50859008^4 < 2^103 << 2^128 */
        if (m <= n / m4) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

ERDOS_EXPORT
int32_t get_core_version(void) {
    return CORE_VERSION;
}

ERDOS_EXPORT
uint64_t test_icbrt_u128(uint64_t lo, uint64_t hi) {
    u128 n = ((u128)hi << 64) | (u128)lo;
    return icbrt_u128(n);
}

ERDOS_EXPORT
uint64_t test_i5rt_u128(uint64_t lo, uint64_t hi) {
    u128 n = ((u128)hi << 64) | (u128)lo;
    return i5rt_u128(n);
}

ERDOS_EXPORT
uint64_t get_init_diagnostics(int32_t which) {
    if (atomic_load_explicit(&TABLES_READY, memory_order_acquire) != 1) return 0;
    if (which == 0) return (uint64_t)NUM_ALL_PRIMES;
    if (which == 1) return (uint64_t)SMALL_PRIME_COUNT;
    if (which == 2) return (uint64_t)NUM_PROD_CHUNKS;
    if (which >= 100 && which <= 100 + MAX_N_TRACK2) return B5_BOUND[which - 100];
    return 0;
}

ERDOS_EXPORT
int32_t init_all(void) {
    if (atomic_load_explicit(&TABLES_READY, memory_order_acquire) == 1) {
        return ERR_OK;
    }
    while (atomic_flag_test_and_set_explicit(&INIT_LOCK, memory_order_acquire)) {
        /* spin safely until initializing thread completes */
    }
    if (atomic_load_explicit(&TABLES_READY, memory_order_relaxed) == 0) {
        /* 1. Track 1 lock prime powers Q = p^A <= 2^62 */
        for (int j = 0; j < NUM_LOCK_PRIMES; j++) {
            uint32_t p = LOCK_PRIMES[j];
            uint32_t vp60 = 0;
            int t = MAX_N_TRACK1;
            while (t >= (int)p) { t /= (int)p; vp60 += (uint32_t)t; }
            uint64_t Q = 1;
            uint32_t a = 0;
            const uint64_t CAP = (1ULL << 62);
            while (a < vp60 && Q <= CAP / p) {
                Q *= p;
                a++;
            }
            LOCK_Q[j] = Q;
            LOCK_A_MAX[j] = a;
            FACT_MOD_LOCK[0][j] = 1 % Q;
            for (int i = 1; i <= MAX_N_TRACK1; i++) {
                FACT_MOD_LOCK[i][j] = (uint64_t)(((u128)FACT_MOD_LOCK[i - 1][j] * (u128)i) % (u128)Q);
            }
        }

        /* 2. Residue tables for all primes < 300 */
        bool comp300[300];
        for (int i = 0; i < 300; i++) comp300[i] = false;
        for (int i = 2; i < 300; i++) {
            if (!comp300[i]) {
                for (int j = i * i; j < 300; j += i) comp300[j] = true;
                for (int r = 0; r < i; r++) {
                    IS_QR_SMALL[i][r] = false;
                    IS_CR_SMALL[i][r] = false;
                    IS_R5_SMALL[i][r] = false;
                }
                for (uint64_t x = 0; x < (uint64_t)i; x++) {
                    uint64_t x2 = (x * x) % (uint64_t)i;
                    uint64_t x3 = (x2 * x) % (uint64_t)i;
                    uint64_t x5 = (x3 * x2) % (uint64_t)i;
                    IS_QR_SMALL[i][x2] = true;
                    IS_CR_SMALL[i][x3] = true;
                    IS_R5_SMALL[i][x5] = true;
                }
            }
        }

        /* 3. Packed CRT leaf buckets for Squares, Cubes, Fifths */
        for (int b = 0; b < 3; b++) {
            uint64_t M = 1;
            for (int k = 0; k < 6; k++) M *= SQ_LEAF_P[b][k];
            SQ_LEAF_M[b] = M;
            FACT_MOD_SQ_LEAF[0][b] = 1 % M;
            for (int i = 1; i <= MAX_N_TRACK1; i++) {
                FACT_MOD_SQ_LEAF[i][b] = (uint64_t)(((u128)FACT_MOD_SQ_LEAF[i - 1][b] * (u128)i) % (u128)M);
            }
        }
        for (int b = 0; b < 2; b++) {
            uint64_t M = 1;
            for (int k = 0; k < 6; k++) M *= CB_LEAF_P[b][k];
            CB_LEAF_M[b] = M;
            FACT_MOD_CB_LEAF[0][b] = 1 % M;
            for (int i = 1; i <= MAX_N_TRACK1; i++) {
                FACT_MOD_CB_LEAF[i][b] = (uint64_t)(((u128)FACT_MOD_CB_LEAF[i - 1][b] * (u128)i) % (u128)M);
            }
        }
        for (int b = 0; b < 2; b++) {
            uint64_t M = 1;
            for (int k = 0; k < 6; k++) M *= R5_LEAF_P[b][k];
            R5_LEAF_M[b] = M;
            FACT_MOD_R5_LEAF[0][b] = 1 % M;
            for (int i = 1; i <= MAX_N_TRACK1; i++) {
                FACT_MOD_R5_LEAF[i][b] = (uint64_t)(((u128)FACT_MOD_R5_LEAF[i - 1][b] * (u128)i) % (u128)M);
            }
        }

        /* 4. Track 2 128-bit factorials, S_N, and B_N = floor(S_N^(1/5)) */
        FACTS_U128[0] = 1;
        SUM_FACTS_U128[0] = 0;
        B5_BOUND[0] = 0;
        for (int i = 1; i <= MAX_N_TRACK2; i++) {
            FACTS_U128[i] = FACTS_U128[i - 1] * (u128)i;
            SUM_FACTS_U128[i] = SUM_FACTS_U128[i - 1] + FACTS_U128[i];
            B5_BOUND[i] = i5rt_u128(SUM_FACTS_U128[i]);
        }

        /* 5. Sieve all primes up to PRIME_SIEVE_MAX (1,600,000) */
        for (int i = 0; i <= PRIME_SIEVE_MAX; i++) SIEVE_COMP[i] = 0;
        for (int i = 2; i * i <= PRIME_SIEVE_MAX; i++) {
            if (!SIEVE_COMP[i]) {
                for (int j = i * i; j <= PRIME_SIEVE_MAX; j += i) SIEVE_COMP[j] = 1;
            }
        }
        NUM_ALL_PRIMES = 0;
        SMALL_PRIME_COUNT = 0;
        for (int i = 2; i <= PRIME_SIEVE_MAX; i++) {
            if (!SIEVE_COMP[i]) {
                ALL_PRIMES[NUM_ALL_PRIMES++] = (uint32_t)i;
                if (i <= SMALL_PRIME_CUT) SMALL_PRIME_COUNT++;
            }
        }

        /* 6. Pack primes > 5000 into 64-bit product chunks (< 2^64) for fast gcd64 screening */
        NUM_PROD_CHUNKS = 0;
        int idx = SMALL_PRIME_COUNT;
        while (idx < NUM_ALL_PRIMES) {
            uint64_t prod = 1;
            int start = idx;
            uint8_t len = 0;
            while (idx < NUM_ALL_PRIMES && prod <= UINT64_MAX / ALL_PRIMES[idx]) {
                prod *= ALL_PRIMES[idx];
                idx++;
                len++;
            }
            PROD_CHUNKS[NUM_PROD_CHUNKS].prod = prod;
            PROD_CHUNKS[NUM_PROD_CHUNKS].start = (uint32_t)start;
            PROD_CHUNKS[NUM_PROD_CHUNKS].max_prime = ALL_PRIMES[idx - 1];
            PROD_CHUNKS[NUM_PROD_CHUNKS].len = len;
            NUM_PROD_CHUNKS++;
        }

        atomic_store_explicit(&TABLES_READY, 1, memory_order_release);
    }
    atomic_flag_clear_explicit(&INIT_LOCK, memory_order_release);
    return ERR_OK;
}

/* ---------- Helper: lock descriptors per idx for Track 1 ---------- */
typedef struct {
    int prime_idx;
    uint32_t p;
    uint32_t a_now;
    uint64_t p_pow;
} StepLock;

static int build_step_locks(int idx, StepLock *out, int active_primes) {
    int cnt = 0;
    for (int j = 0; j < active_primes; j++) {
        uint32_t p = LOCK_PRIMES[j];
        if ((uint32_t)idx < p) break;
        if (idx % (int)p != 0) continue;
        uint32_t vp = 0;
        int t = idx;
        while (t >= (int)p) { t /= (int)p; vp += (uint32_t)t; }
        uint32_t a_eff = (vp < LOCK_A_MAX[j]) ? vp : LOCK_A_MAX[j];
        uint64_t pw = 1;
        for (uint32_t k = 0; k < a_eff; k++) pw *= p;
        out[cnt].prime_idx = j;
        out[cnt].p = p;
        out[cnt].a_now = a_eff;
        out[cnt].p_pow = pw;
        cnt++;
    }
    return cnt;
}

static inline bool check_sq_lock_mod(uint64_t r_full, const StepLock *lk) {
    uint64_t r = r_full % lk->p_pow;
    if (r == 0) return true;
    uint32_t p = lk->p;
    if (p == 2) {
        uint32_t v = (uint32_t)__builtin_ctzll(r);
        if (v & 1) return false;
        uint64_t u = r >> v;
        uint32_t b = lk->a_now - v;
        if (b >= 3) return (u & 7ULL) == 1ULL;
        if (b == 2) return (u & 3ULL) == 1ULL;
        return true;
    } else {
        uint32_t v = 0;
        while (r % p == 0) { r /= p; v++; }
        if (v & 1) return false;
        return IS_QR_SMALL[p][r % p];
    }
}

static inline bool check_cb_lock_mod(uint64_t r_full, const StepLock *lk) {
    uint64_t r = r_full % lk->p_pow;
    if (r == 0) return true;
    uint32_t p = lk->p;
    if (p == 2) {
        uint32_t v = (uint32_t)__builtin_ctzll(r);
        return (v % 3) == 0;
    } else {
        uint32_t v = 0;
        while (r % p == 0) { r /= p; v++; }
        if (v % 3 != 0) return false;
        if (p == 3) {
            uint32_t b = lk->a_now - v;
            if (b >= 2) {
                uint64_t m9 = r % 9;
                return (m9 == 1 || m9 == 8);
            }
            return true;
        }
        if (p % 3 == 1) return IS_CR_SMALL[p][r % p];
        return true;
    }
}

static inline bool check_r5_lock_mod(uint64_t r_full, const StepLock *lk) {
    uint64_t r = r_full % lk->p_pow;
    if (r == 0) return true;
    uint32_t p = lk->p;
    if (p == 2) {
        uint32_t v = (uint32_t)__builtin_ctzll(r);
        return (v % 5) == 0;
    } else {
        uint32_t v = 0;
        while (r % p == 0) { r /= p; v++; }
        if (v % 5 != 0) return false;
        if (p == 5) {
            uint32_t b = lk->a_now - v;
            if (b >= 2) {
                uint64_t m25 = r % 25;
                return (m25 == 1 || m25 == 7 || m25 == 18 || m25 == 24);
            }
            return true;
        }
        if (p % 5 == 1) return IS_R5_SMALL[p][r % p];
        return true;
    }
}

static int validate_prefix_args(int N, int max_n, int prefix_len, uint64_t prefix_mask) {
    if (atomic_load_explicit(&TABLES_READY, memory_order_acquire) != 1) return ERR_NOT_INIT;
    if (N < 1 || N > max_n) return ERR_BAD_N;
    if (prefix_len < 0 || prefix_len >= N) return ERR_BAD_PREFIX;
    if (prefix_mask & 1ULL) return ERR_BAD_PREFIX;
    if (prefix_len == 0) {
        if (prefix_mask != 0) return ERR_BAD_PREFIX;
    } else {
        uint64_t allowed = ((1ULL << prefix_len) - 1ULL) << 1;
        if ((prefix_mask & ~allowed) != 0) return ERR_BAD_PREFIX;
    }
    return ERR_OK;
}

/* ---------- TRACK 1: MULTI-MOD SQUARES / CUBES / FIFTHS WITH EXACT TREE COUNTERS ---------- */
typedef struct {
    int N;
    int prefix_len;
    uint64_t prefix_mask;
    int active_primes;
    StepLock locks[MAX_N_TRACK1 + 1][5];
    int lock_cnt[MAX_N_TRACK1 + 1];
    uint64_t *out_masks;
    uint64_t max_out;
    uint64_t out_cnt;
    uint64_t nodes_visited;
    uint64_t nodes_pruned;
    uint64_t leaves_checked;
    uint64_t nodes_forced;
    uint64_t nodes_branched;
} MultiModCtx;

static void dfs_sq_mm(
    MultiModCtx *ctx, int idx,
    const uint64_t *rem,
    uint64_t l0, uint64_t l1, uint64_t l2,
    uint64_t mask
) {
    ctx->nodes_visited++;
    int lc = ctx->lock_cnt[idx];
    for (int i = 0; i < lc; i++) {
        const StepLock *lk = &ctx->locks[idx][i];
        if (!check_sq_lock_mod(rem[lk->prime_idx], lk)) {
            ctx->nodes_pruned++;
            return;
        }
    }
    if (idx == ctx->N) {
        ctx->leaves_checked++;
        uint64_t f0 = addmod64(l0, FACT_MOD_SQ_LEAF[ctx->N][0], SQ_LEAF_M[0]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = SQ_LEAF_P[0][k];
            if (!IS_QR_SMALL[p][f0 % p]) return;
        }
        uint64_t f1 = addmod64(l1, FACT_MOD_SQ_LEAF[ctx->N][1], SQ_LEAF_M[1]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = SQ_LEAF_P[1][k];
            if (!IS_QR_SMALL[p][f1 % p]) return;
        }
        uint64_t f2 = addmod64(l2, FACT_MOD_SQ_LEAF[ctx->N][2], SQ_LEAF_M[2]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = SQ_LEAF_P[2][k];
            if (!IS_QR_SMALL[p][f2 % p]) return;
        }
        if (ctx->out_cnt < ctx->max_out) {
            ctx->out_masks[ctx->out_cnt] = mask | (1ULL << ctx->N);
        }
        ctx->out_cnt++;
        return;
    }

    if (idx <= ctx->prefix_len) {
        ctx->nodes_forced++;
        if (((ctx->prefix_mask >> idx) & 1ULL) == 0) {
            dfs_sq_mm(ctx, idx + 1, rem, l0, l1, l2, mask);
        } else {
            uint64_t rem2[NUM_LOCK_PRIMES];
            int ap = ctx->active_primes;
            for (int j = 0; j < ap; j++) rem2[j] = addmod64(rem[j], FACT_MOD_LOCK[idx][j], LOCK_Q[j]);
            dfs_sq_mm(
                ctx, idx + 1, rem2,
                addmod64(l0, FACT_MOD_SQ_LEAF[idx][0], SQ_LEAF_M[0]),
                addmod64(l1, FACT_MOD_SQ_LEAF[idx][1], SQ_LEAF_M[1]),
                addmod64(l2, FACT_MOD_SQ_LEAF[idx][2], SQ_LEAF_M[2]),
                mask | (1ULL << idx)
            );
        }
    } else {
        ctx->nodes_branched++;
        dfs_sq_mm(ctx, idx + 1, rem, l0, l1, l2, mask);
        uint64_t rem2[NUM_LOCK_PRIMES];
        int ap = ctx->active_primes;
        for (int j = 0; j < ap; j++) rem2[j] = addmod64(rem[j], FACT_MOD_LOCK[idx][j], LOCK_Q[j]);
        dfs_sq_mm(
            ctx, idx + 1, rem2,
            addmod64(l0, FACT_MOD_SQ_LEAF[idx][0], SQ_LEAF_M[0]),
            addmod64(l1, FACT_MOD_SQ_LEAF[idx][1], SQ_LEAF_M[1]),
            addmod64(l2, FACT_MOD_SQ_LEAF[idx][2], SQ_LEAF_M[2]),
            mask | (1ULL << idx)
        );
    }
}

ERDOS_EXPORT
int32_t scan_squares_chunk(
    int N, int prefix_len, uint64_t prefix_mask,
    uint64_t *out_masks, uint64_t max_out, uint64_t *stats
) {
    int err = validate_prefix_args(N, MAX_N_TRACK1, prefix_len, prefix_mask);
    if (err != ERR_OK) return err;

    MultiModCtx ctx;
    ctx.N = N; ctx.prefix_len = prefix_len; ctx.prefix_mask = prefix_mask;
    ctx.out_masks = out_masks; ctx.max_out = max_out;
    ctx.out_cnt = 0; ctx.nodes_visited = 0; ctx.nodes_pruned = 0;
    ctx.leaves_checked = 0; ctx.nodes_forced = 0; ctx.nodes_branched = 0;

    int ap = 0;
    while (ap < NUM_LOCK_PRIMES && (int)LOCK_PRIMES[ap] <= N) ap++;
    ctx.active_primes = ap;
    for (int i = 1; i <= N; i++) ctx.lock_cnt[i] = build_step_locks(i, ctx.locks[i], ap);

    uint64_t rem0[NUM_LOCK_PRIMES];
    for (int j = 0; j < ap; j++) rem0[j] = 0;
    dfs_sq_mm(&ctx, 1, rem0, 0, 0, 0, 0);

    stats[0] = ctx.nodes_visited;
    stats[1] = ctx.nodes_pruned;
    stats[2] = ctx.leaves_checked;
    stats[3] = ctx.out_cnt;
    stats[4] = ctx.leaves_checked - ctx.out_cnt;
    stats[5] = ctx.nodes_forced;
    stats[6] = ctx.nodes_branched;
    return (ctx.out_cnt > max_out) ? ERR_OVERFLOW : ERR_OK;
}

static void dfs_cb_mm(
    MultiModCtx *ctx, int idx,
    const uint64_t *rem,
    uint64_t l0, uint64_t l1,
    uint64_t mask
) {
    ctx->nodes_visited++;
    int lc = ctx->lock_cnt[idx];
    for (int i = 0; i < lc; i++) {
        const StepLock *lk = &ctx->locks[idx][i];
        if (!check_cb_lock_mod(rem[lk->prime_idx], lk)) {
            ctx->nodes_pruned++;
            return;
        }
    }
    if (idx == ctx->N) {
        ctx->leaves_checked++;
        uint64_t f0 = addmod64(l0, FACT_MOD_CB_LEAF[ctx->N][0], CB_LEAF_M[0]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = CB_LEAF_P[0][k];
            if (!IS_CR_SMALL[p][f0 % p]) return;
        }
        uint64_t f1 = addmod64(l1, FACT_MOD_CB_LEAF[ctx->N][1], CB_LEAF_M[1]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = CB_LEAF_P[1][k];
            if (!IS_CR_SMALL[p][f1 % p]) return;
        }
        if (ctx->out_cnt < ctx->max_out) {
            ctx->out_masks[ctx->out_cnt] = mask | (1ULL << ctx->N);
        }
        ctx->out_cnt++;
        return;
    }

    if (idx <= ctx->prefix_len) {
        ctx->nodes_forced++;
        if (((ctx->prefix_mask >> idx) & 1ULL) == 0) {
            dfs_cb_mm(ctx, idx + 1, rem, l0, l1, mask);
        } else {
            uint64_t rem2[NUM_LOCK_PRIMES];
            int ap = ctx->active_primes;
            for (int j = 0; j < ap; j++) rem2[j] = addmod64(rem[j], FACT_MOD_LOCK[idx][j], LOCK_Q[j]);
            dfs_cb_mm(
                ctx, idx + 1, rem2,
                addmod64(l0, FACT_MOD_CB_LEAF[idx][0], CB_LEAF_M[0]),
                addmod64(l1, FACT_MOD_CB_LEAF[idx][1], CB_LEAF_M[1]),
                mask | (1ULL << idx)
            );
        }
    } else {
        ctx->nodes_branched++;
        dfs_cb_mm(ctx, idx + 1, rem, l0, l1, mask);
        uint64_t rem2[NUM_LOCK_PRIMES];
        int ap = ctx->active_primes;
        for (int j = 0; j < ap; j++) rem2[j] = addmod64(rem[j], FACT_MOD_LOCK[idx][j], LOCK_Q[j]);
        dfs_cb_mm(
            ctx, idx + 1, rem2,
            addmod64(l0, FACT_MOD_CB_LEAF[idx][0], CB_LEAF_M[0]),
            addmod64(l1, FACT_MOD_CB_LEAF[idx][1], CB_LEAF_M[1]),
            mask | (1ULL << idx)
        );
    }
}

ERDOS_EXPORT
int32_t scan_cubes_chunk(
    int N, int prefix_len, uint64_t prefix_mask,
    uint64_t *out_masks, uint64_t max_out, uint64_t *stats
) {
    int err = validate_prefix_args(N, MAX_N_TRACK1, prefix_len, prefix_mask);
    if (err != ERR_OK) return err;

    MultiModCtx ctx;
    ctx.N = N; ctx.prefix_len = prefix_len; ctx.prefix_mask = prefix_mask;
    ctx.out_masks = out_masks; ctx.max_out = max_out;
    ctx.out_cnt = 0; ctx.nodes_visited = 0; ctx.nodes_pruned = 0;
    ctx.leaves_checked = 0; ctx.nodes_forced = 0; ctx.nodes_branched = 0;

    int ap = 0;
    while (ap < NUM_LOCK_PRIMES && (int)LOCK_PRIMES[ap] <= N) ap++;
    ctx.active_primes = ap;
    for (int i = 1; i <= N; i++) ctx.lock_cnt[i] = build_step_locks(i, ctx.locks[i], ap);

    uint64_t rem0[NUM_LOCK_PRIMES];
    for (int j = 0; j < ap; j++) rem0[j] = 0;
    dfs_cb_mm(&ctx, 1, rem0, 0, 0, 0);

    stats[0] = ctx.nodes_visited;
    stats[1] = ctx.nodes_pruned;
    stats[2] = ctx.leaves_checked;
    stats[3] = ctx.out_cnt;
    stats[4] = ctx.leaves_checked - ctx.out_cnt;
    stats[5] = ctx.nodes_forced;
    stats[6] = ctx.nodes_branched;
    return (ctx.out_cnt > max_out) ? ERR_OVERFLOW : ERR_OK;
}

static void dfs_r5_mm(
    MultiModCtx *ctx, int idx,
    const uint64_t *rem,
    uint64_t l0, uint64_t l1,
    uint64_t mask
) {
    ctx->nodes_visited++;
    int lc = ctx->lock_cnt[idx];
    for (int i = 0; i < lc; i++) {
        const StepLock *lk = &ctx->locks[idx][i];
        if (!check_r5_lock_mod(rem[lk->prime_idx], lk)) {
            ctx->nodes_pruned++;
            return;
        }
    }
    if (idx == ctx->N) {
        ctx->leaves_checked++;
        uint64_t f0 = addmod64(l0, FACT_MOD_R5_LEAF[ctx->N][0], R5_LEAF_M[0]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = R5_LEAF_P[0][k];
            if (!IS_R5_SMALL[p][f0 % p]) return;
        }
        uint64_t f1 = addmod64(l1, FACT_MOD_R5_LEAF[ctx->N][1], R5_LEAF_M[1]);
        for (int k = 0; k < 6; k++) {
            uint32_t p = R5_LEAF_P[1][k];
            if (!IS_R5_SMALL[p][f1 % p]) return;
        }
        if (ctx->out_cnt < ctx->max_out) {
            ctx->out_masks[ctx->out_cnt] = mask | (1ULL << ctx->N);
        }
        ctx->out_cnt++;
        return;
    }

    if (idx <= ctx->prefix_len) {
        ctx->nodes_forced++;
        if (((ctx->prefix_mask >> idx) & 1ULL) == 0) {
            dfs_r5_mm(ctx, idx + 1, rem, l0, l1, mask);
        } else {
            uint64_t rem2[NUM_LOCK_PRIMES];
            int ap = ctx->active_primes;
            for (int j = 0; j < ap; j++) rem2[j] = addmod64(rem[j], FACT_MOD_LOCK[idx][j], LOCK_Q[j]);
            dfs_r5_mm(
                ctx, idx + 1, rem2,
                addmod64(l0, FACT_MOD_R5_LEAF[idx][0], R5_LEAF_M[0]),
                addmod64(l1, FACT_MOD_R5_LEAF[idx][1], R5_LEAF_M[1]),
                mask | (1ULL << idx)
            );
        }
    } else {
        ctx->nodes_branched++;
        dfs_r5_mm(ctx, idx + 1, rem, l0, l1, mask);
        uint64_t rem2[NUM_LOCK_PRIMES];
        int ap = ctx->active_primes;
        for (int j = 0; j < ap; j++) rem2[j] = addmod64(rem[j], FACT_MOD_LOCK[idx][j], LOCK_Q[j]);
        dfs_r5_mm(
            ctx, idx + 1, rem2,
            addmod64(l0, FACT_MOD_R5_LEAF[idx][0], R5_LEAF_M[0]),
            addmod64(l1, FACT_MOD_R5_LEAF[idx][1], R5_LEAF_M[1]),
            mask | (1ULL << idx)
        );
    }
}

ERDOS_EXPORT
int32_t scan_fifths_chunk(
    int N, int prefix_len, uint64_t prefix_mask,
    uint64_t *out_masks, uint64_t max_out, uint64_t *stats
) {
    int err = validate_prefix_args(N, MAX_N_TRACK1, prefix_len, prefix_mask);
    if (err != ERR_OK) return err;

    MultiModCtx ctx;
    ctx.N = N; ctx.prefix_len = prefix_len; ctx.prefix_mask = prefix_mask;
    ctx.out_masks = out_masks; ctx.max_out = max_out;
    ctx.out_cnt = 0; ctx.nodes_visited = 0; ctx.nodes_pruned = 0;
    ctx.leaves_checked = 0; ctx.nodes_forced = 0; ctx.nodes_branched = 0;

    int ap = 0;
    while (ap < NUM_LOCK_PRIMES && (int)LOCK_PRIMES[ap] <= N) ap++;
    ctx.active_primes = ap;
    for (int i = 1; i <= N; i++) ctx.lock_cnt[i] = build_step_locks(i, ctx.locks[i], ap);

    uint64_t rem0[NUM_LOCK_PRIMES];
    for (int j = 0; j < ap; j++) rem0[j] = 0;
    dfs_r5_mm(&ctx, 1, rem0, 0, 0, 0);

    stats[0] = ctx.nodes_visited;
    stats[1] = ctx.nodes_pruned;
    stats[2] = ctx.leaves_checked;
    stats[3] = ctx.out_cnt;
    stats[4] = ctx.leaves_checked - ctx.out_cnt;
    stats[5] = ctx.nodes_forced;
    stats[6] = ctx.nodes_branched;
    return (ctx.out_cnt > max_out) ? ERR_OVERFLOW : ERR_OK;
}

/* ---------- TRACK 2: 100% DETERMINISTIC B = floor(S_N^(1/5)) ENGINE ---------- */
/*
 * Mathematical theorem (100% IFF, zero factorization, zero primality testing):
 * For 1 <= X <= S_N, let B = floor(S_N^(1/5)).
 * Strip all prime factors p <= B from X, rejecting immediately if any has v_p(X) == 1.
 * For the remaining cofactor R (all prime factors > B):
 *   R is powerful  <==>  R is a perfect square OR R is a perfect cube!
 * Proof: Every prime q | R satisfies q >= B + 1, so q^5 > S_N >= X >= R.
 * Thus Omega(R) <= 4. If R is powerful (every prime exponent >= 2), the only possible
 * prime-exponent signatures of R are empty (R=1=1^2), (2) (q^2), (3) (q^3), (4) (q^4=(q^2)^2),
 * or (2,2) (q1^2 q2^2 = (q1 q2)^2) -- all of which are perfect squares or perfect cubes.
 * Conversely, any square or cube automatically has all prime exponents >= 2. Q.E.D.
 */
static inline bool leaf_powerful_b5(u128 total, uint64_t b_limit, int chunk_limit, bool full_b_covered) {
    if (total <= 1) return true;
    u128 x = total;

    /* Stage 1: Strip small primes p <= 5000 (fast early reject on v_p == 1) */
    for (int i = 0; i < SMALL_PRIME_COUNT; i++) {
        uint32_t p = ALL_PRIMES[i];
        if ((u128)p * (u128)p > x) return false; /* x > 1 is proven prime -> v_x == 1 */
        if (x % p == 0) {
            x /= p;
            if (x % p != 0) return false; /* v_p == 1 -> proven NOT powerful */
            while (x % p == 0) x /= p;
            if (x == 1) return true;
        }
    }

    /* Stage 2: Strip primes 5000 < p <= B_N via packed 64-bit product chunks + gcd64 */
    for (int ci = 0; ci < chunk_limit; ci++) {
        const ProdChunk *ch = &PROD_CHUNKS[ci];
        uint32_t first_p = ALL_PRIMES[ch->start];
        if ((u128)first_p * (u128)first_p > x) return false; /* x > 1 is proven prime */
        uint64_t r = (uint64_t)(x % (u128)ch->prod);
        if (r == 0 || gcd64(r, ch->prod) > 1) {
            for (int k = 0; k < (int)ch->len; k++) {
                uint32_t p = ALL_PRIMES[ch->start + k];
                if (x % p == 0) {
                    x /= p;
                    if (x % p != 0) return false; /* v_p == 1 -> proven NOT powerful */
                    while (x % p == 0) x /= p;
                    if (x == 1) return true;
                }
            }
        }
    }

    /* If B_N exceeded PRIME_SIEVE_MAX (only for N >= 30), defer remaining stripping to Python! */
    if (!full_b_covered) {
        return true;
    }

    /* Stage 3: All primes <= B_N stripped. Check exact square or exact cube (100% IFF)! */
    if (x == 1) return true;
    if (x <= (u128)b_limit * (u128)b_limit) return false; /* x > 1 has no factor <= b_limit => prime! */

    u128 sr = isqrt_u128(x);
    if (sr * sr == x) return true;

    uint64_t cr = icbrt_u128(x);
    if ((u128)cr * (u128)cr * (u128)cr == x) return true;

    return false;
}

typedef struct {
    int N;
    int prefix_len;
    uint64_t prefix_mask;
    u128 top_fact;
    uint64_t b_limit;
    int chunk_limit;
    bool full_b_covered;
    uint32_t freeze_p[MAX_N_TRACK2 + 2];
    uint64_t *out_masks;
    uint64_t max_out;
    uint64_t out_cnt;
    uint64_t nodes_visited;
    uint64_t nodes_pruned;
    uint64_t leaves_checked;
    uint64_t leaves_provably_rejected;
    uint64_t nodes_forced;
    uint64_t nodes_branched;
} Track2Ctx;

static void dfs_powerful(Track2Ctx *ctx, int idx, u128 s, uint64_t mask) {
    ctx->nodes_visited++;
    uint32_t fp = ctx->freeze_p[idx];
    if (fp != 0) {
        if (s % fp == 0 && s % ((uint64_t)fp * fp) != 0) {
            ctx->nodes_pruned++;
            return;
        }
    }
    if (idx == ctx->N) {
        ctx->leaves_checked++;
        u128 total = s + ctx->top_fact;
        if (leaf_powerful_b5(total, ctx->b_limit, ctx->chunk_limit, ctx->full_b_covered)) {
            if (ctx->out_cnt < ctx->max_out) {
                ctx->out_masks[ctx->out_cnt] = mask | (1ULL << ctx->N);
            }
            ctx->out_cnt++;
        } else {
            ctx->leaves_provably_rejected++;
        }
        return;
    }

    if (idx <= ctx->prefix_len) {
        ctx->nodes_forced++;
        if (((ctx->prefix_mask >> idx) & 1ULL) == 0) {
            dfs_powerful(ctx, idx + 1, s, mask);
        } else {
            dfs_powerful(ctx, idx + 1, s + FACTS_U128[idx], mask | (1ULL << idx));
        }
    } else {
        ctx->nodes_branched++;
        dfs_powerful(ctx, idx + 1, s, mask);
        dfs_powerful(ctx, idx + 1, s + FACTS_U128[idx], mask | (1ULL << idx));
    }
}

ERDOS_EXPORT
int32_t scan_powerful_chunk(
    int N, int prefix_len, uint64_t prefix_mask,
    uint64_t *out_masks, uint64_t max_out, uint64_t *stats
) {
    int err = validate_prefix_args(N, MAX_N_TRACK2, prefix_len, prefix_mask);
    if (err != ERR_OK) return err;

    Track2Ctx ctx;
    ctx.N = N;
    ctx.prefix_len = prefix_len;
    ctx.prefix_mask = prefix_mask;
    ctx.top_fact = FACTS_U128[N];
    ctx.b_limit = B5_BOUND[N];
    ctx.full_b_covered = (ctx.b_limit <= (uint64_t)PRIME_SIEVE_MAX);

    int clim = 0;
    if (ctx.b_limit > SMALL_PRIME_CUT) {
        while (clim < NUM_PROD_CHUNKS) {
            clim++;
            if ((uint64_t)PROD_CHUNKS[clim - 1].max_prime >= ctx.b_limit) break;
        }
    }
    ctx.chunk_limit = clim;

    ctx.out_masks = out_masks;
    ctx.max_out = max_out;
    ctx.out_cnt = 0;
    ctx.nodes_visited = 0;
    ctx.nodes_pruned = 0;
    ctx.leaves_checked = 0;
    ctx.leaves_provably_rejected = 0;
    ctx.nodes_forced = 0;
    ctx.nodes_branched = 0;

    for (int i = 0; i <= MAX_N_TRACK2 + 1; i++) ctx.freeze_p[i] = 0;
    for (int j = 0; j < NUM_LOCK_PRIMES; j++) {
        uint32_t p = LOCK_PRIMES[j];
        if ((int)(2 * p) <= N) ctx.freeze_p[2 * p] = p;
    }

    dfs_powerful(&ctx, 1, 0, 0);

    stats[0] = ctx.nodes_visited;
    stats[1] = ctx.nodes_pruned;
    stats[2] = ctx.leaves_checked;
    stats[3] = ctx.out_cnt;
    stats[4] = ctx.leaves_provably_rejected;
    stats[5] = ctx.nodes_forced;
    stats[6] = ctx.nodes_branched;
    return (ctx.out_cnt > max_out) ? ERR_OVERFLOW : ERR_OK;
}

/* Exported test hook for Track 2 deterministic B5 leaf evaluator & chunk product inspection */
ERDOS_EXPORT
int32_t test_leaf_powerful_b5(uint64_t lo, uint64_t hi, int32_t N) {
    if (atomic_load_explicit(&TABLES_READY, memory_order_acquire) != 1) return ERR_NOT_INIT;
    if (N < 1 || N > MAX_N_TRACK2) return ERR_BAD_N;
    u128 total = ((u128)hi << 64) | (u128)lo;
    uint64_t b_limit = B5_BOUND[N];
    bool full_b_covered = (b_limit <= (uint64_t)PRIME_SIEVE_MAX);
    int clim = 0;
    if (b_limit > SMALL_PRIME_CUT) {
        while (clim < NUM_PROD_CHUNKS) {
            clim++;
            if ((uint64_t)PROD_CHUNKS[clim - 1].max_prime >= b_limit) break;
        }
    }
    return leaf_powerful_b5(total, b_limit, clim, full_b_covered) ? 1 : 0;
}

ERDOS_EXPORT
uint64_t get_chunk_prod(int32_t chunk_idx) {
    if (atomic_load_explicit(&TABLES_READY, memory_order_acquire) != 1) return 0;
    if (chunk_idx < 0 || chunk_idx >= NUM_PROD_CHUNKS) return 0;
    return PROD_CHUNKS[chunk_idx].prod;
}
