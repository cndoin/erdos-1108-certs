"""Integral controls for degree separation in docs/QUANTITATIVE_TOP.md."""

from itertools import product, combinations_with_replacement
from math import factorial, gcd, prod


def check(condition, case):
    if not condition:
        raise ArithmeticError(case)


def grid(xs, n, Q):
    seen = {}
    for b in range(Q**len(xs) + 1):
        box = tuple(b*x % n*Q//n for x in xs)
        if box in seen:
            a = seen[box]
            q = b-a
            ds = tuple(b*x//n - a*x//n for x in xs)
            check(1 <= q <= Q**len(xs), (xs, Q, q))
            for x, d in zip(xs, ds):
                check(0 <= d <= q and abs(q*x-d*n)*Q < n, (n, Q, x, q, d))
            return q, ds
        seen[box] = b
    raise ArithmeticError("pigeonhole failure")


def products(step, q, length, wiggle):
    # Include offsets around each grid point and both endpoints.
    n = q*step
    digits = [(i, factorial(i*step+e)) for i in range(q+1)
              for e in range(-wiggle, wiggle+1) if 1 <= i*step+e <= n]
    terms = [[] for _ in range(length*q+1)]
    for r in range(length+1):
        for word in combinations_with_replacement(digits, r):
            terms[sum(i for i, _ in word)].append(prod(v for _, v in word))
    G = 0
    low = sum(map(sum, terms))
    good = 0
    for group in reversed(terms):
        low -= sum(group)
        G = gcd(G, *group)
        if G > low:
            good += 1
            check(all(x % G == 0 for x in group), (step, q, G))
    return good, len(terms)


def main():
    count = 0
    for n in (1, 2, 7, 16, 23):
        for r in range(4):
            for xs in product(range(n+1), repeat=r):
                for Q in (1, 2, 3, 5):
                    grid(xs, n, Q)
                    count += 1
    passes = total = 0
    # Small parameters may miss the separation threshold.
    for step, q, length, w in product((3, 16, 64, 192), (2, 3, 4), (2, 3), (0, 1)):
        ok, size = products(step, q, length, w)
        passes += ok
        total += size
        if step >= 192:
            check(ok == size, (step, q, length, w, ok, size))
    check(0 < passes < total, "need both separated and unseparated examples")
    print(f"PASS: {count} simultaneous grids, {passes}/{total} separated degree cuts")


if __name__ == "__main__":
    main()
