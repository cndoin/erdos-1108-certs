"""Run the normalized prefix certificate with a compiled inner loop."""

import argparse
from math import isqrt

import numpy as np
from numba import njit


@njit
def inverse_mod(value, prime):
    result = 1
    exponent = prime - 2
    while exponent:
        if exponent & 1:
            result = result * value % prime
        value = value * value % prime
        exponent >>= 1
    return result


@njit
def witness(primes, first, prefix, depth, tables, keys, lengths):
    for i in range(first, len(primes)):
        p = primes[i]
        if p > prefix[0]:
            break
        row = i % len(keys)
        if keys[row] != p:
            keys[row] = p
            tables[row, 0] = 1
            lengths[row] = 1
        total = 0
        for j in range(depth):
            offset = 2 * p - 1 - prefix[j]
            if offset < 0:
                continue
            needed = min(offset + 1, tables.shape[1])
            while lengths[row] < needed:
                k = lengths[row]
                tables[row, k] = tables[row, k - 1] * inverse_mod(p - k, p) % p
                lengths[row] += 1
            residue = tables[row, needed - 1]
            for k in range(needed, offset + 1):
                residue = residue * inverse_mod(p - k, p) % p
            total += residue
        if total % p:
            return 2 * p
    return 0


@njit
def verify_interval(primes, start, stop, terms):
    tables = np.empty((256, 2048), dtype=np.int64)
    keys = np.zeros(256, dtype=np.int64)
    lengths = np.zeros(256, dtype=np.int64)
    prefix = np.empty(terms, dtype=np.int64)
    limits = np.empty(terms, dtype=np.int64)
    for minimum in range(start, stop + 1):
        prefix[0] = minimum
        first = np.searchsorted(primes, minimum // 2, side="right")
        depth = 1
        while depth:
            cutoff = witness(primes, first, prefix, depth, tables, keys, lengths)
            if cutoff == 0:
                return prefix[:depth].copy()
            if depth < terms and prefix[depth - 1] + 1 < cutoff:
                limits[depth] = cutoff
                prefix[depth] = prefix[depth - 1] + 1
                depth += 1
                continue
            while depth > 1:
                prefix[depth - 1] += 1
                if prefix[depth - 1] < limits[depth - 1]:
                    break
                depth -= 1
            if depth == 1:
                break
    return np.empty(0, dtype=np.int64)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-start", type=int, required=True)
    parser.add_argument("--max-start", type=int, required=True)
    parser.add_argument("--terms", type=int, default=4)
    args = parser.parse_args()
    if not 5 <= args.min_start <= args.max_start <= 100_000_000 or not 2 <= args.terms <= 100:
        parser.error("Require 5 <= min-start <= max-start <= 100000000 and 2 <= terms <= 100")
    prime = np.ones(args.max_start + 1, dtype=np.bool_)
    prime[:2] = False
    for p in range(2, isqrt(args.max_start) + 1):
        if prime[p]:
            prime[p * p :: p] = False
    primes = np.flatnonzero(prime)
    for start in range(args.min_start, args.max_start + 1, 50_000):
        stop = min(start + 49_999, args.max_start)
        unresolved = verify_interval(primes, start, stop, args.terms)
        if unresolved.size:
            raise RuntimeError(f"No valuation-one witness for prefix {unresolved.tolist()}")
        print(f"Excluded powerful sums through {args.terms} terms with minima {start} to {stop}.", flush=True)


if __name__ == "__main__":
    main()
