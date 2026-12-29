"""Integer controls of the floor and binomial steps in POWER_RANGE.md."""

from fractions import Fraction as Q
from math import gcd, isqrt


def check(ok, case):
    if not ok:
        raise ArithmeticError(case)


def prime_list(n):
    a = bytearray([1])*(n+1)
    for i in range(2, isqrt(n)+1):
        if a[i]:
            a[i*i::i] = bytes((n-i*i)//i + 1)
    return [p for p in range(2, n+1) if a[p]]


def denominators():
    cases = 0
    # The denominator of binom(i/q,j) should be supported only at q.
    for q in (2, 3, 5, 7, 11, 13):
        for i in range(q):
            value = Q(1)
            for j in range(1, 151):
                value *= Q(i-(j-1)*q, j*q)
                d = value.denominator
                while d % q == 0:
                    d //= q
                check(d == 1, (i, q, j, value))
                cases += 1
    return cases


def budgets():
    margins = []
    for d in (2, 3):
        for q, h, delta in ((3, 3505, Q(1, 2)), (2, 3750, Q(3, 4))):
            extra = q*(h-1)**d - (q-1)*3003**d - 4203**d
            check(extra > 0 and 40*h < 39*(3000 + 1200*delta), (d, q))
            margins.append(extra)
    return margins


def cells():
    count = avoided = 0
    a = 2_520_000
    primes = prime_list(a//7)
    for L in (7, 11):
        pool = [p for p in primes if a//p == L]
        for B in (32, 55, 80):
            b = B*a
            m = B*L+B//2
            selected = [p for p in pool if b//p == m]
            for v in range(1, 6):
                for u in range(v+1, 2*v+1):
                    if gcd(u, v) != 1:
                        continue
                    for delta in (-1, 0, 1):
                        N = (u*b+delta*a)//v
                        check(N > b and min(selected)**2 > N, (L, B, u, v, N))
                        floors = {N//p for p in selected}
                        pair = next((n for n in sorted(floors) if n+1 in floors), None)
                        check(pair is not None, ("cell", L, B, u, v, delta))
                        if (v*pair-u*m) % L == 0:
                            avoided += 1
                            pair += 1
                        check((v*pair-u*m) % L != 0, "adjacent floors")
                        p = next(p for p in selected if N//p == pair)
                        for l in range(1, L):
                            for i in (0, 13, 999, 10**6):
                                for j in (1, 33, 808):
                                    e1 = i*(a//p) + l*u*(b//p)
                                    e2 = j*(a//p) + l*v*(N//p)
                                    check((e1-e2) % L != 0, "unseparated")
                                    count += 1
    check(avoided > 0, "missing shift coverage")
    return count, avoided


if __name__ == "__main__":
    n, shifts = cells()
    print(f"PASS: {n} order comparisons, {shifts} floor switches, "
          f"{denominators()} binomials, volume margins {budgets()}")
