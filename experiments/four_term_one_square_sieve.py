"""Classify squares 1 + a! + b! + c! with bounded second index."""

from math import isqrt

try:
    from gmpy2 import isqrt as fast_isqrt
except ImportError:
    fast_isqrt = isqrt


def main():
    max_second = 1_000
    max_third_for_square_prefix = 10_000
    prime_limit = 12_000
    primes = [
        p for p in range(3, prime_limit + 1, 2)
        if all(p % d for d in range(3, isqrt(p) + 1, 2))
    ]
    factorials = [1]
    for n in range(1, prime_limit + 1):
        factorials.append(n * factorials[-1])

    def nonresidue_cutoff(value, index):
        for p in primes:
            if p > index and pow(value % p, (p - 1) // 2, p) == p - 1:
                return p
        raise RuntimeError(f"No nonresidue witness above index {index}")

    square_pairs = []
    square_triples = []
    solutions = []
    finite_cases = 0
    for a in range(2, max_second + 1):
        pair = 1 + factorials[a]
        if isqrt(pair) ** 2 == pair:
            square_pairs.append(a)
            upper = max_third_for_square_prefix + 1
        else:
            upper = nonresidue_cutoff(pair, a)

        for b in range(a + 1, upper):
            triple = pair + factorials[b]
            root = fast_isqrt(triple)
            if root * root == triple:
                square_triples.append((a, b, int(root)))
                continue

            cutoff = nonresidue_cutoff(triple, b)
            finite_cases += cutoff - b - 1
            for c in range(b + 1, cutoff):
                total = triple + factorials[c]
                root = fast_isqrt(total)
                if root * root == total:
                    solutions.append((a, b, c, int(root)))

    print(f"Square pairs (a): {square_pairs}")
    print(f"Square triples (a, b, root): {square_triples}")
    print(f"Square sums (a, b, c, root): {solutions}")
    print(f"Exact checks below the last-index cutoffs: {finite_cases}")


if __name__ == "__main__":
    main()
