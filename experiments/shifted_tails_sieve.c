#include <stdint.h>
#include <stdlib.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

static inline uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t m) {
    /* All callers use reduced operands and a modulus at most UINT32_MAX. */
    return (a * b) % m;
}

static uint64_t powmod_u64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod_u64(r, a, m);
        a = mulmod_u64(a, a, m);
        e >>= 1;
    }
    return r;
}

static int is_prime_exact(uint64_t n) {
    if (n < 2) return 0;
    if (n == 2 || n == 3) return 1;
    if (n % 2 == 0 || n % 3 == 0) return 0;
    for (uint64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

/*
 * Deterministic multi-prime cubic/quadratic residue sieve for:
 *   - 8 + n! = y^3   (4 <= n <= max_n)
 *   - 144 + n! = y^2 (6 <= n <= max_n)
 *
 * Uses primes p > max_n with p == 1 (mod 6):
 *   - If r = (8 + n!) mod p != 0 and r^((p-1)/3) != 1 (mod p), then 8 + n! is guaranteed
 *     NOT a cube (witnessed deterministically by p).
 *   - If r = (144 + n!) mod p != 0 and r^((p-1)/2) != 1 (mod p), then 144 + n! is guaranteed
 *     NOT a square (witnessed deterministically by p).
 */
EXPORT int run_shifted_tails_sieve(
    uint32_t max_n,
    int max_primes,
    uint32_t *out_cube_witness,
    uint32_t *out_sq_witness,
    uint64_t *out_primes_used_arr,
    int *out_primes_used_count,
    uint32_t *out_cube_survivors,
    uint32_t *out_sq_survivors
) {
    if (max_n < 10 || max_n == UINT32_MAX || max_primes < 1) return -1;
    for (uint32_t i = 0; i <= max_n; i++) {
        out_cube_witness[i] = 0;
        out_sq_witness[i] = 0;
    }

    uint32_t rem_cube = max_n - 3; /* n in [4, max_n] */
    uint32_t rem_sq = max_n - 5;   /* n in [6, max_n] */

    uint64_t p = (uint64_t)max_n + 1;
    while (p % 6 != 1) p++;

    int used = 0;
    for (; used < max_primes && (rem_cube > 0 || rem_sq > 1); p += 6) {
        if (p > UINT32_MAX) return -2;
        if (!is_prime_exact(p)) continue;
        out_primes_used_arr[used++] = p;
        uint64_t e3 = (p - 1) / 3;
        uint64_t e2 = (p - 1) / 2;
        uint64_t fact = 1;
        for (uint32_t n = 1; n <= max_n; n++) {
            fact = mulmod_u64(fact, n, p);
            if (n >= 4 && out_cube_witness[n] == 0) {
                uint64_t r = (fact + 8) % p;
                if (r != 0 && powmod_u64(r, e3, p) != 1) {
                    out_cube_witness[n] = (uint32_t)p;
                    rem_cube--;
                }
            }
            if (n >= 6 && out_sq_witness[n] == 0) {
                uint64_t r = (fact + 144) % p;
                if (r != 0 && powmod_u64(r, e2, p) != 1) {
                    out_sq_witness[n] = (uint32_t)p;
                    rem_sq--;
                }
            }
        }
    }

    *out_primes_used_count = used;
    *out_cube_survivors = rem_cube;
    *out_sq_survivors = rem_sq;
    return 0;
}
