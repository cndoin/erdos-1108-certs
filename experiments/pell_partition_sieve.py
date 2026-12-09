#!/usr/bin/env python3
"""Screen prime-power assignments in n! = C a(a+1) without computing a root."""

from __future__ import annotations

import argparse
from math import isqrt, prod


def primes_through(limit: int) -> list[int]:
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = b"\x00" * ((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if prime[p]]


def factorial_quotient_powers(
    n: int, divisor: int, primes: list[int]
) -> list[tuple[int, int]] | None:
    powers = []
    for p in primes:
        if p > n:
            break
        exponent = 0
        term = n // p
        while term:
            exponent += term
            term //= p
        while divisor % p == 0:
            divisor //= p
            exponent -= 1
        if exponent < 0:
            return None
        if exponent:
            powers.append((p, exponent))
    return powers if divisor == 1 else None


def character_rows(powers: list[tuple[int, int]]) -> list[int]:
    rows = []
    for i, (p, exponent) in enumerate(powers):
        if p == 2:
            negative_classes = []
            if exponent >= 2:
                negative_classes.append({3, 7})
            if exponent >= 3:
                negative_classes.append({3, 5})
            for classes in negative_classes:
                off = sum(
                    1 << j
                    for j, (q, e) in enumerate(powers)
                    if j != i and pow(q, e, 8) in classes
                )
                diagonal = (off.bit_count() + (7 in classes)) % 2
                rows.append(off | (diagonal << i))
        else:
            off = sum(
                1 << j
                for j, (q, e) in enumerate(powers)
                if j != i and e % 2 and pow(q, (p - 1) // 2, p) == p - 1
            )
            diagonal = (off.bit_count() + (p % 4 == 3)) % 2
            rows.append(off | (diagonal << i))
    return rows


def kernel_echelon(rows: list[int]) -> dict[int, int]:
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return pivots


def assignment_screen(
    powers: list[tuple[int, int]], maximum_free: int
) -> tuple[int, bool, bool] | None:
    """Return projected dimension and whether even and odd Pell indices survive."""
    odd_mask = sum(1 << i for i, (_, e) in enumerate(powers) if e % 2)
    even_rows = {}
    constraints = []
    for row in character_rows(powers):
        even_bit = row & ~odd_mask
        if not even_bit:
            constraints.append(row)
        elif even_bit in even_rows:
            constraints.append(row ^ even_rows[even_bit])
        else:
            even_rows[even_bit] = row

    pivots = kernel_echelon(constraints)
    free = [i for i in range(len(powers)) if (odd_mask >> i) & 1 and i not in pivots]
    if len(free) > maximum_free:
        return None

    prime_powers = [p**e for p, e in powers]
    quotient = prod(prime_powers)
    free_even_product = prod(
        q
        for i, q in enumerate(prime_powers)
        if not ((odd_mask >> i) & 1) and (1 << i) not in even_rows
    )
    survivors = [False, False]
    for bit_pattern in range(1 << len(free)):
        assignment = sum(1 << i for j, i in enumerate(free) if (bit_pattern >> j) & 1)
        for pivot, row in sorted(pivots.items()):
            if (assignment & row).bit_count() % 2:
                assignment |= 1 << pivot

        odd_pell_index = bool(assignment)
        for even_bit, row in even_rows.items():
            if (assignment & row).bit_count() % 2:
                assignment |= even_bit

        minimum = prod(q for i, q in enumerate(prime_powers) if (assignment >> i) & 1)
        maximum = minimum * free_even_product
        if minimum * (minimum - 1) <= quotient <= maximum * (maximum - 1):
            survivors[odd_pell_index] = True

    return len(free), survivors[0], survivors[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-n", type=int, default=9)
    parser.add_argument("--max-n", type=int, default=300)
    parser.add_argument("--divisor", type=int, default=576, help="C in n! = C a(a+1)")
    parser.add_argument("--max-free-bits", type=int, default=12)
    args = parser.parse_args()
    if not 2 <= args.min_n <= args.max_n or args.divisor < 1 or args.max_free_bits < 0:
        parser.error("require 2 <= min-n <= max-n, a positive divisor and a nonnegative cap")

    primes = primes_through(args.max_n)
    nonintegral = skipped = odd_linear_exclusions = odd_exclusions = full_exclusions = 0
    maximum_dimension = 0
    for n in range(args.min_n, args.max_n + 1):
        powers = factorial_quotient_powers(n, args.divisor, primes)
        if powers is None:
            nonintegral += 1
            continue
        result = assignment_screen(powers, args.max_free_bits)
        if result is None:
            skipped += 1
            continue
        dimension, even_survives, odd_survives = result
        maximum_dimension = max(maximum_dimension, dimension)
        odd_linear_exclusions += dimension == 0
        odd_exclusions += not odd_survives
        full_exclusions += not even_survives and not odd_survives

    print(f"C={args.divisor}, n={args.min_n}..{args.max_n}")
    print(f"Nonintegral quotients: {nonintegral}. Skipped by dimension cap: {skipped}.")
    print(f"Largest enumerated squarefree dimension: {maximum_dimension}.")
    print(f"Odd Pell index excluded by character rows alone: {odd_linear_exclusions}.")
    print(f"Odd Pell index excluded after size bounds: {odd_exclusions}.")
    print(f"All solutions excluded after size bounds: {full_exclusions}.")


if __name__ == "__main__":
    main()
