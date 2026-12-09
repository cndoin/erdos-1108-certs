"""Exact prefix sieve for four-term factorial sums with min S >= 5."""

import argparse
from array import array
from bisect import bisect_right
from collections import Counter
import json
from functools import cache, lru_cache
from math import factorial, gcd, isqrt

from verify_certificates import DEFAULT_CERT_JSON, verify_core_math


@cache
def residues(p):
    values = array("I", [1])
    for n in range(1, 2 * p):
        values.append(values[-1] * n % (p * p))
    return values


@lru_cache(maxsize=4096)
def normalized_residues(p):
    # (2p-1)!/p is congruent to ((p-1)!)^2 = 1 modulo p.
    return [1]


def normalized_factorial(n, p):
    if n >= 2 * p:
        return 0
    values = normalized_residues(p)
    distance = 2 * p - 1 - n
    while len(values) <= distance:
        factor = 2 * p - len(values)
        values.append(values[-1] * pow(factor, -1, p) % p)
    return values[distance]


def certify_large_minima(min_start, max_start, terms):
    prime = bytearray(b"\1") * (max_start + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(max_start) + 1):
        if prime[p]:
            prime[p * p :: p] = b"\0" * ((max_start - p * p) // p + 1)
    primes = [p for p in range(2, max_start + 1) if prime[p]]
    max_depth = 0

    def scan(prefix, eligible):
        nonlocal max_depth
        max_depth = max(max_depth, len(prefix))
        for i in eligible:
            p = primes[i]
            if sum(normalized_factorial(n, p) for n in prefix) % p:
                if len(prefix) < terms:
                    for n in range(prefix[-1] + 1, 2 * p):
                        scan((*prefix, n), eligible)
                return
        raise RuntimeError(f"No valuation-one witness for prefix {prefix}")

    for m in range(min_start, max_start + 1):
        eligible = range(bisect_right(primes, m // 2), bisect_right(primes, m))
        scan((m,), eligible)
    print(f"Excluded every powerful {terms}-term sum with minimum in [{min_start}, {max_start}].")
    if max_depth < terms:
        print(f"Searched all term counts; maximum visited prefix length was {max_depth}.")


def valuation(value, p):
    exponent = 0
    while value % p == 0:
        exponent += 1
        value //= p
    return exponent


def power_exponent(value, primes):
    # Every exponent divides the gcd of these two exact valuations.
    common = gcd(valuation(value, 2), valuation(value, 3))
    if common <= 1:
        return None
    for q in primes:
        if q > common:
            break
        if common % q:
            continue
        if q == 2:
            if isqrt(value) ** 2 == value:
                return q
            continue
        root = 1 << ((value.bit_length() + q - 1) // q)
        while True:
            lower = ((q - 1) * root + value // root ** (q - 1)) // q
            if lower >= root:
                break
            root = lower
        if root ** q == value:
            return q
    if common > primes[-1]:
        raise RuntimeError(f"Prime table cannot certify exponent bound {common}")
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-start", type=int, default=5)
    parser.add_argument("--max-start", type=int, default=1000)
    parser.add_argument("--normalized", action="store_true", help="require a prime witness at every node")
    parser.add_argument("--terms", type=int, default=4, help="number of terms in normalized mode")
    parser.add_argument("--refine-powerful", action="store_true", help="test residual prefixes at primes up to 1000000")
    args = parser.parse_args()
    if args.normalized:
        if args.refine_powerful:
            parser.error("--refine-powerful uses the original prefix sieve")
        if not 5 <= args.min_start <= args.max_start or args.terms < 2:
            parser.error("Require 5 <= min-start <= max-start and terms >= 2")
        certify_large_minima(args.min_start, args.max_start, args.terms)
        return
    if args.terms != 4:
        parser.error("--terms requires --normalized")
    if not 5 <= args.min_start <= args.max_start <= 30000:
        parser.error("Require 5 <= min-start <= max-start <= 30000")
    data = json.loads(DEFAULT_CERT_JSON.read_text(encoding="utf-8"))
    verify_core_math(data)
    witnesses = {
        (*pair, row["n3"]): int(row["witness_prime_p"])
        for pair in ((6, 9), (10, 12))
        for row in data[f"prefix_{pair[0]}_{pair[1]}"]
    }
    primes = [
        p for p in range(2, 2 * args.max_start + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]
    unresolved = Counter()
    bounded = {}
    powers = []
    power_unresolved = []
    tested = 0
    leaf_excluded = 0
    shortened = {}

    if args.refine_powerful:
        from gmpy2 import fac, gcd as big_gcd, primorial
        from sympy import factorint

        extra_primes_product = primorial(1_000_000) // primorial(primes[-1])

        def extra_witness(prefix):
            value = sum(fac(n) for n in prefix)
            shared = int(big_gcd(value, extra_primes_product))
            for p in sorted(factorint(shared)):
                if not primes[-1] < p <= 1_000_000 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
                    raise RuntimeError(f"Invalid proposed prime witness: {p}")
                if value % p == 0 and value % (p * p):
                    return p
            return None

    def check_power(prefix):
        nonlocal tested
        tested += 1
        value = sum(factorial(n) for n in prefix)
        exponent = power_exponent(value, primes)
        if exponent is not None:
            powers.append((prefix, exponent))

    def scan_power_tail(prefix):
        value = sum(factorial(n) for n in prefix)
        locks = sorted(
            ((e + 1) * p, e)
            for p in primes
            if (e := valuation(value, p))
        )
        common = 0
        for cutoff, e in locks:
            common = gcd(common, e)
            if common == 1:
                for n in range(prefix[-1] + 1, cutoff):
                    check_power((*prefix, n))
                return
        cutoff = locks[-1][0]
        if common == 2:
            # Preserve the unit modulo p after dividing by p**e.
            square_cutoffs = []
            for p in primes[1:]:
                e = valuation(value, p)
                unit = value // p ** e
                if pow(unit, (p - 1) // 2, p) == p - 1:
                    square_cutoffs.append(p * (e + 1))
            if square_cutoffs:
                for n in range(prefix[-1] + 1, max(cutoff, min(square_cutoffs))):
                    check_power((*prefix, n))
                return
        for n in range(prefix[-1] + 1, cutoff):
            check_power((*prefix, n))
        power_unresolved.append((prefix, cutoff, common))

    def scan(prefix, eligible_primes):
        nonlocal leaf_excluded
        for p in eligible_primes:
            values = residues(p)
            remainder = sum(values[n] for n in prefix if n < 2 * p) % (p * p)
            if remainder and remainder % p == 0:
                if len(prefix) < 4:
                    for n in range(prefix[-1] + 1, 2 * p):
                        scan((*prefix, n), eligible_primes)
                return
        if len(prefix) == 3 and prefix in witnesses:
            bounded[prefix] = 2 * witnesses[prefix] - 1
            if args.refine_powerful:
                p = extra_witness(prefix)
                if p is not None and 2 * p - 1 < bounded[prefix]:
                    bounded[prefix] = 2 * p - 1
                    shortened[prefix] = p
            scan_power_tail(prefix)
            return
        if len(prefix) == 4:
            check_power(prefix)
            if args.refine_powerful and extra_witness(prefix) is not None:
                leaf_excluded += 1
                return
        else:
            power_unresolved.append(prefix)
        unresolved[prefix[0], len(prefix)] += 1

    for m in range(args.min_start, args.max_start + 1):
        scan((m,), primes[bisect_right(primes, m // 2):])
    print(sorted(unresolved.items()))
    print(f"Certified residual triples: {len(bounded)}")
    if bounded:
        print(f"Largest residual fourth-index upper bound: {max(bounded.values())}")
    print(f"Exact power checks: {tested}; powers: {powers}")
    print(f"Residual power exponent-gcd counts: {Counter(row[2] for row in power_unresolved)}")
    if args.refine_powerful:
        print(f"Additional powerful exclusions among complete tuples: {leaf_excluded}")
        print(f"Improved triple cutoffs: {len(shortened)}; prime witnesses: {sorted(shortened.items())}")


if __name__ == "__main__":
    main()
