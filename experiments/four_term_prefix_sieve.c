/* Exhaustive Wilson-normalized prefix sieve for at most four terms. */
#include <inttypes.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

enum {
    CACHE_ROWS = 32, CACHE_WIDTH = 2048, HASH_BUCKETS = 128,
    BLOCK_SIZE = 4096, PROGRESS_STEP = 1000000,
    MAX_MINIMUM = 100000000, MAX_THREADS = 1024
};

struct row {
    uint32_t prime, length, product;
    uint32_t residue[CACHE_WIDTH];
    uint16_t head[HASH_BUCKETS], link[CACHE_WIDTH];
};

struct worker {
    struct row cache[CACHE_ROWS];
    uint64_t nodes;
    uint32_t prefix[4];
};

struct prime_range {
    const uint32_t *primes;
    size_t first, end;
};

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

static unsigned bucket(uint32_t residue)
{
    return (residue * UINT32_C(2654435761)) >> 25;
}

static void extend(struct row *row, uint32_t p, uint32_t offset)
{
    uint32_t last = offset < CACHE_WIDTH ? offset : CACHE_WIDTH - 1;
    if (row->prime != p) {
        row->prime = p;
        row->length = 0;
        row->product = 1;
        memset(row->head, 0, sizeof row->head);
    }
    if (last < row->length)
        return;

    /* Wilson gives residue[k] = 1 / ((-1)^k k!) mod p.
       Extend with one inverse, then recover the remaining values backwards. */
    uint32_t first = row->length;
    for (uint32_t k = first ? first : 1; k <= last; ++k)
        row->product = multiply(row->product, p - k, p);
    uint32_t residue = last ? inverse(row->product, p) : 1;
    for (uint32_t k = last; k > first; --k) {
        row->residue[k] = residue;
        residue = multiply(residue, p - k, p);
    }
    row->residue[first] = residue;

    /* Links are offsets plus one. New offsets go at the head in descending order. */
    for (uint32_t k = first; k <= last; ++k) {
        unsigned h = bucket(row->residue[k]);
        row->link[k] = row->head[h];
        row->head[h] = (uint16_t)(k + 1);
    }
    row->length = last + 1;
}

static uint32_t residue_at(const struct row *row, uint32_t offset)
{
    if (offset < CACHE_WIDTH)
        return row->residue[offset];

    uint32_t p = row->prime, product = row->product;
    for (uint32_t k = row->length; k <= offset; ++k)
        product = multiply(product, p - k, p);
    return inverse(product, p);
}

static uint32_t prefix_sum(const struct worker *worker, const struct row *row,
                           uint32_t twice_prime, unsigned depth)
{
    uint32_t sum = 0;
    for (unsigned j = 0; j < depth && worker->prefix[j] < twice_prime; ++j)
        sum += residue_at(row, twice_prime - 1 - worker->prefix[j]);
    return sum;
}

static int scan(struct worker *worker, const struct prime_range *range, unsigned depth);

static int check_leaves(struct worker *worker, const struct prime_range *range,
                        struct row *row, uint32_t p, uint32_t residue)
{
    uint32_t leaves = 2 * p - 1 - worker->prefix[2];
    if (!leaves)
        return 1;
    uint32_t target = p - residue;
    worker->nodes += leaves;

    /* Only children with normalized residue -prefix can escape this witness.
       Probe those children using the original increasing prime order. */
    if (leaves > CACHE_WIDTH) {
        uint32_t k = leaves - 1;
        uint32_t value = residue_at(row, k);
        for (; k >= CACHE_WIDTH; --k) {
            if (value == target) {
                worker->prefix[3] = 2 * p - 1 - k;
                if (!scan(worker, range, 4))
                    return 0;
            }
            value = multiply(value, p - k, p);
        }
        /* A leaf search can replace the row. Restore before reading links. */
        extend(row, p, 2 * p - 1 - worker->prefix[0]);
    }
    uint16_t link = row->head[bucket(target)];
    while (link) {
        uint32_t k = link - 1;
        link = row->link[k];
        if (k >= leaves || row->residue[k] != target)
            continue;
        worker->prefix[3] = 2 * p - 1 - k;
        if (!scan(worker, range, 4))
            return 0;
        extend(row, p, 2 * p - 1 - worker->prefix[0]);
    }
    return 1;
}

static int check_thirds(struct worker *worker, const struct prime_range *range,
                        struct row *row, uint32_t p, uint32_t residue)
{
    uint32_t max_offset = 2 * p - 1 - worker->prefix[0];
    for (uint32_t next = worker->prefix[1] + 1; next < 2 * p; ++next) {
        worker->prefix[2] = next;
        uint32_t sum = residue + residue_at(row, 2 * p - 1 - next);
        if (sum == p) {
            if (!scan(worker, range, 3))
                return 0;
            extend(row, p, max_offset);
        } else {
            ++worker->nodes;
            if (!check_leaves(worker, range, row, p, sum < p ? sum : sum - p))
                return 0;
        }
    }
    return 1;
}

static int scan(struct worker *worker, const struct prime_range *range, unsigned depth)
{
    if (depth < 4)
        ++worker->nodes;
    for (size_t i = range->first; i < range->end; ++i) {
        uint32_t p = range->primes[i];
        struct row *row = &worker->cache[i % CACHE_ROWS];
        extend(row, p, 2 * p - 1 - worker->prefix[0]);
        uint32_t residue = prefix_sum(worker, row, 2 * p, depth) % p;
        if (!residue)
            continue;
        if (depth == 3)
            return worker->prefix[2] >= 2 * p ? 1 :
                   check_leaves(worker, range, row, p, residue);
        if (depth == 4)
            return 1;
        /* If the first prime still witnesses the third prefix, it is the
           original search's first witness and preserves its exact node count. */
        if (depth == 2 && i == range->first)
            return check_thirds(worker, range, row, p, residue);

        /* Factorials from (2p)! onward are divisible by p^2. */
        for (uint32_t next = worker->prefix[depth - 1] + 1; next < 2 * p; ++next) {
            worker->prefix[depth] = next;
            if (!scan(worker, range, depth + 1))
                return 0;
        }
        return 1;
    }

#ifdef _OPENMP
#pragma omp critical(four_term_diagnostic)
#endif
    {
        fputs("No valuation-one witness for prefix", stderr);
        for (unsigned j = 0; j < depth; ++j)
            fprintf(stderr, " %" PRIu32, worker->prefix[j]);
        fputc('\n', stderr);
    }
    return 0;
}

static uint32_t parse_number(const char *arg, uint32_t limit)
{
    uint32_t value = 0;
    for (; *arg >= '0' && *arg <= '9'; ++arg) {
        value = 10 * value + (uint32_t)(*arg - '0');
        if (value > limit)
            return 0;
    }
    return *arg == '\0' ? value : 0;
}

struct options {
    uint32_t start, stop, threads;
    const char *json_path;
};

static int parse_arguments(int argc, char **argv, struct options *opts)
{
    opts->threads = 1;
    if (argc == 3 && argv[1][0] != '-') {
        opts->start = parse_number(argv[1], MAX_MINIMUM);
        opts->stop = parse_number(argv[2], MAX_MINIMUM);
    } else {
        for (int i = 1; i + 1 < argc; i += 2) {
            if (strcmp(argv[i], "--min-start") == 0)
                opts->start = parse_number(argv[i + 1], MAX_MINIMUM);
            else if (strcmp(argv[i], "--max-start") == 0)
                opts->stop = parse_number(argv[i + 1], MAX_MINIMUM);
            else if (strcmp(argv[i], "--threads") == 0)
                opts->threads = parse_number(argv[i + 1], MAX_THREADS);
            else if (strcmp(argv[i], "--json-out") == 0)
                opts->json_path = argv[i + 1];
            else
                return 0;
        }
        if (argc % 2 == 0)
            return 0;
    }
    return opts->start >= 5 && opts->stop >= opts->start && opts->threads;
}

static uint32_t *make_primes(uint32_t stop, size_t *count)
{
    unsigned char *composite = calloc(stop / 2 + 1, sizeof *composite);
    if (!composite)
        return NULL;
    for (uint32_t p = 3; p <= stop / p; p += 2) {
        if (composite[p / 2])
            continue;
        for (uint32_t multiple = p * p; multiple <= stop; multiple += 2 * p)
            composite[multiple / 2] = 1;
    }

    *count = 1;
    for (uint32_t p = 3; p <= stop; p += 2)
        *count += !composite[p / 2];
    uint32_t *primes = malloc(*count * sizeof *primes);
    if (primes) {
        primes[0] = 2;
        size_t i = 1;
        for (uint32_t p = 3; p <= stop; p += 2)
            if (!composite[p / 2])
                primes[i++] = p;
    }
    free(composite);
    return primes;
}

static size_t upper_bound(const uint32_t *primes, size_t count, uint32_t value)
{
    size_t first = 0, last = count;
    while (first < last) {
        size_t middle = first + (last - first) / 2;
        if (primes[middle] <= value)
            first = middle + 1;
        else
            last = middle;
    }
    return first;
}

static double wall_time(void)
{
#ifdef _OPENMP
    return omp_get_wtime();
#else
    struct timespec now = {0, 0};
    timespec_get(&now, TIME_UTC);
    return (double)now.tv_sec + (double)now.tv_nsec / 1000000000.0;
#endif
}

static int write_result(FILE *out, const struct options *opts, uint64_t nodes)
{
    return fprintf(out,
                   "{\"min_start\":%" PRIu32 ",\"max_start\":%" PRIu32
                   ",\"max_terms\":4,\"minima_checked\":%" PRIu32
                   ",\"prefixes_checked\":%" PRIu64 ",\"unresolved\":0}\n",
                   opts->start, opts->stop, opts->stop - opts->start + 1, nodes) >= 0;
}

int main(int argc, char **argv)
{
    struct options opts = {0};
    if (!parse_arguments(argc, argv, &opts)) {
        fputs("Usage: four_term_prefix_sieve --min-start MIN --max-start MAX"
              " [--threads N] [--json-out PATH]\n"
              "Legacy form: four_term_prefix_sieve MIN MAX\n"
              "5 <= MIN <= MAX <= 100000000, 1 <= N <= 1024\n", stderr);
        return EXIT_FAILURE;
    }

    unsigned threads = 1;
#ifdef _OPENMP
    omp_set_dynamic(0);
    threads = opts.threads;
#else
    if (opts.threads != 1)
        fputs("OpenMP unavailable. Running with one thread.\n", stderr);
#endif
    struct worker *workers = calloc(threads, sizeof *workers);
    size_t count;
    uint32_t *primes = make_primes(opts.stop, &count);
    if (!workers || !primes) {
        fputs("Could not allocate prime sieve or worker state\n", stderr);
        free(workers);
        free(primes);
        return EXIT_FAILURE;
    }

    atomic_int failed = 0;
    uint32_t total = opts.stop - opts.start + 1, completed = 0, report = PROGRESS_STEP;
    int blocks = (int)((total + BLOCK_SIZE - 1) / BLOCK_SIZE);
    double started = wall_time();

#ifdef _OPENMP
#pragma omp parallel num_threads(threads)
#endif
    {
        unsigned id = 0;
#ifdef _OPENMP
        id = (unsigned)omp_get_thread_num();
#pragma omp single
        fprintf(stderr, "OpenMP workers: %d\n", omp_get_num_threads());
#pragma omp for schedule(dynamic)
#endif
        for (int block = 0; block < blocks; ++block) {
            if (atomic_load_explicit(&failed, memory_order_relaxed))
                continue;
            uint32_t lo = opts.start + (uint32_t)block * BLOCK_SIZE;
            uint32_t hi = lo + BLOCK_SIZE - 1 < opts.stop ? lo + BLOCK_SIZE - 1 : opts.stop;
            struct prime_range range = {primes, upper_bound(primes, count, lo / 2),
                                        upper_bound(primes, count, lo)};
            uint32_t m = lo;
            for (; m <= hi && !atomic_load_explicit(&failed, memory_order_relaxed); ++m) {
                while (range.first < count && primes[range.first] <= m / 2)
                    ++range.first;
                while (range.end < count && primes[range.end] <= m)
                    ++range.end;
                workers[id].prefix[0] = m;
                if (!scan(&workers[id], &range, 1)) {
                    atomic_store_explicit(&failed, 1, memory_order_relaxed);
                    break;
                }
            }

#ifdef _OPENMP
#pragma omp critical(four_term_progress)
#endif
            {
                completed += m - lo;
                if (completed >= report) {
                    double elapsed = wall_time() - started;
                    if (elapsed < 0)
                        elapsed = 0;
                    fprintf(stderr, "Progress: %" PRIu32 "/%" PRIu32
                            " minima, ETA %.1f s\n", completed, total,
                            elapsed * (total - completed) / completed);
                    report += PROGRESS_STEP;
                }
            }
        }
    }

    uint64_t nodes = 0;
    for (unsigned i = 0; i < threads; ++i)
        nodes += workers[i].nodes;
    free(workers);
    free(primes);
    if (atomic_load_explicit(&failed, memory_order_relaxed) || completed != total)
        return EXIT_FAILURE;

    if (opts.json_path) {
        FILE *file = fopen(opts.json_path, "w");
        if (!file) {
            perror(opts.json_path);
            return EXIT_FAILURE;
        }
        int written = write_result(file, &opts, nodes);
        if (fclose(file) != 0 || !written) {
            fprintf(stderr, "Could not write result to %s\n", opts.json_path);
            return EXIT_FAILURE;
        }
    }
    return write_result(stdout, &opts, nodes) && fflush(stdout) == 0 ?
           EXIT_SUCCESS : EXIT_FAILURE;
}
