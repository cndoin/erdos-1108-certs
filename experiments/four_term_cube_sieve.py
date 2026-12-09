"""Certify four-term cubes or squares with a fixed leading pair and arbitrary last index."""

import argparse
from bisect import bisect_right
from functools import lru_cache
from math import factorial, isqrt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-index", type=int, default=10_000)
    parser.add_argument("--lookahead", type=int, default=1_500)
    branch = parser.add_mutually_exclusive_group()
    branch.add_argument("--square", action="store_true", help="test 144 + a! + b! for a >= 9")
    branch.add_argument(
        "--square-tail", nargs="?", const=5_184, type=int, choices=(9, 841, 5_184),
        metavar="SHIFT", help="test a square shift plus one factorial (default shift: 5184)",
    )
    args = parser.parse_args()
    max_index, lookahead = args.max_index, args.lookahead
    min_index, shift, degree = (9, 144, 2) if args.square else (7, 8, 3)
    if args.square_tail is not None:
        shift, degree = args.square_tail, 2
        min_index = {9: 4, 841: 7, 5_184: 8}[shift]
    if max_index < min_index or lookahead < 1:
        parser.error(f"require --max-index >= {min_index} and --lookahead >= 1")
    limit = max_index + lookahead
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = b"\0" * ((limit - p * p) // p + 1)

    primes = [p for p in range(1 + degree, limit + 1, degree) if prime[p]]

    @lru_cache(maxsize=128)
    def residue_table(p):
        return [p - 1]

    def factorial_mod(n, p):
        if n >= p:
            return 0
        # Wilson gives (p-1)! = -1. Extend only as far as the requested index.
        table = residue_table(p)
        distance = p - 1 - n
        while len(table) <= distance:
            factor = p - len(table)
            table.append(table[-1] * pow(factor, -1, p) % p)
        return table[distance]

    finite_cases = 0
    square_solutions = []
    for a in range(min_index, max_index + 1):
        witnesses = primes[bisect_right(primes, a):bisect_right(primes, a + lookahead)]
        for p in witnesses:
            if pow(shift + factorial_mod(a, p), (p - 1) // degree, p) not in (0, 1):
                cutoff = p
                break
        else:
            if args.square_tail is not None:
                value = shift + factorial(a)
                root = isqrt(value)
                if root * root == value:
                    square_solutions.append((a, root))
                    continue
            raise RuntimeError(f"No nonresidue witness for index {a}")

        if args.square_tail is not None:
            continue

        candidates = set(range(a + 1, cutoff))
        finite_cases += len(candidates)
        for p in witnesses:
            prefix = shift + factorial_mod(a, p)
            candidates = {
                b for b in candidates
                if pow(prefix + factorial_mod(b, p), (p - 1) // degree, p) in (0, 1)
            }
            if not candidates:
                break
        if candidates:
            raise RuntimeError(f"Survivors for a={a}: {sorted(candidates)}")

    count = max_index - min_index + 1
    if args.square_tail is not None:
        print(f"Shift {shift}, indices {min_index} to {max_index}: {count - len(square_solutions)} excluded.")
        print(f"Exact square solutions (index, root): {square_solutions}")
    else:
        print(f"Excluded all b > a for {count} indices; checked {finite_cases} finite pairs.")


if __name__ == "__main__":
    main()
