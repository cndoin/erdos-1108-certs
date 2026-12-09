/* C11 exhaustive normalized prefix sieve for at most four terms. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { CACHE_ROWS = 256, CACHE_WIDTH = 2048, MAX_MINIMUM = 100000000 };

struct row {
    uint32_t prime, length, residue[CACHE_WIDTH];
};

static struct row cache[CACHE_ROWS];
static uint64_t nodes;

static uint32_t multiply(uint32_t a, uint32_t b, uint32_t p)
{
    return (uint32_t)((uint64_t)a * b % p);
}

static uint32_t inverse(uint32_t value, uint32_t p)
{
    uint32_t result = 1;
    for (uint32_t exponent = p - 2; exponent; exponent >>= 1) {
        if (exponent & 1)
            result = multiply(result, value, p);
        value = multiply(value, value, p);
    }
    return result;
}

static uint32_t normalized(uint32_t index, uint32_t p, struct row *row)
{
    if (index >= 2 * p)
        return 0;
    /* Wilson: (2p-1)!/p = 1 mod p. Walk backwards by dividing by -k. */
    uint32_t offset = 2 * p - 1 - index;
    uint32_t needed = offset < CACHE_WIDTH ? offset + 1 : CACHE_WIDTH;
    while (row->length < needed) {
        uint32_t k = row->length;
        row->residue[k] = multiply(row->residue[k - 1], inverse(p - k, p), p);
        ++row->length;
    }
    uint32_t result = row->residue[needed - 1];
    for (uint32_t k = needed; k <= offset; ++k)
        result = multiply(result, inverse(p - k, p), p);
    return result;
}

static int scan(const uint32_t *primes, size_t first, size_t end,
                uint32_t prefix[4], unsigned depth)
{
    ++nodes;
    for (size_t i = first; i < end; ++i) {
        uint32_t p = primes[i];
        struct row *row = &cache[i % CACHE_ROWS];
        if (row->prime != p) {
            row->prime = p;
            row->length = 1;
            row->residue[0] = 1;
        }
        uint32_t sum = 0;
        for (unsigned j = 0; j < depth; ++j)
            sum += normalized(prefix[j], p, row);
        if (sum % p == 0)
            continue;
        /* Larger factorials are divisible by p^2 and preserve valuation one. */
        if (depth < 4) {
            for (uint32_t next = prefix[depth - 1] + 1; next < 2 * p; ++next) {
                prefix[depth] = next;
                if (depth == 3 && (sum + normalized(next, p, row)) % p != 0) {
                    ++nodes;
                    continue;
                }
                if (!scan(primes, first, end, prefix, depth + 1))
                    return 0;
                /* A recursive call can replace this cache row. */
                if (row->prime != p) {
                    row->prime = p;
                    row->length = 1;
                    row->residue[0] = 1;
                }
            }
        }
        return 1;
    }

    fputs("No valuation-one witness for prefix", stderr);
    for (unsigned j = 0; j < depth; ++j)
        fprintf(stderr, " %" PRIu32, prefix[j]);
    fputc('\n', stderr);
    return 0;
}

static uint32_t minimum_arg(const char *arg)
{
    uint32_t value = 0;
    for (; *arg >= '0' && *arg <= '9'; ++arg) {
        value = 10 * value + (uint32_t)(*arg - '0');
        if (value > MAX_MINIMUM)
            return 0;
    }
    return *arg == '\0' ? value : 0;
}

int main(int argc, char **argv)
{
    uint32_t start = argc == 3 ? minimum_arg(argv[1]) : 0;
    uint32_t stop = argc == 3 ? minimum_arg(argv[2]) : 0;
    if (start < 5 || stop < start) {
        fputs("Usage: four_term_prefix_sieve MIN MAX (5 <= MIN <= MAX <= 100000000)\n", stderr);
        return EXIT_FAILURE;
    }

    unsigned char *composite = calloc((size_t)stop + 1, sizeof *composite);
    uint32_t *primes = malloc((stop / 2 + 1) * sizeof *primes);
    if (!composite || !primes) {
        fputs("Could not allocate prime sieve\n", stderr);
        free(composite);
        free(primes);
        return EXIT_FAILURE;
    }
    size_t count = 0;
    for (uint32_t p = 2; p <= stop; ++p) {
        if (composite[p])
            continue;
        primes[count++] = p;
        if (p <= stop / p) {
            for (uint32_t multiple = p * p; multiple <= stop; multiple += p)
                composite[multiple] = 1;
        }
    }
    free(composite);

    size_t first = 0, end = 0;
    uint32_t prefix[4];
    for (uint32_t m = start; m <= stop; ++m) {
        while (first < count && primes[first] <= m / 2)
            ++first;
        while (end < count && primes[end] <= m)
            ++end;
        prefix[0] = m;
        if (!scan(primes, first, end, prefix, 1)) {
            free(primes);
            return EXIT_FAILURE;
        }
    }
    free(primes);
    printf("{\"min_start\":%" PRIu32 ",\"max_start\":%" PRIu32
           ",\"max_terms\":4,\"minima_checked\":%" PRIu32
           ",\"prefixes_checked\":%" PRIu64 ",\"unresolved\":0}\n",
           start, stop, stop - start + 1, nodes);
    return EXIT_SUCCESS;
}
