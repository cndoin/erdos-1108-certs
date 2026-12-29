"""Finite checks of the terminal weight separation and volume budgets."""

from fractions import Fraction as Q
from math import gcd, isqrt


def check(ok, case):
    if not ok:
        raise ArithmeticError(case)


def primes(n):
    data = bytearray([1]) * (n + 1)
    for i in range(2, isqrt(n) + 1):
        if data[i]:
            data[i*i::i] = bytes((n - i*i)//i + 1)
    return [p for p in range(2, n + 1) if data[p] and 55*n <= 100*p <= 80*n]


def budgets():
    gaps = []
    for d in (2, 3):
        for q, h, delta in ((2, 3200, Q(3, 4)), (3, 3125, Q(1, 2))):
            diff = q*(h-1)**d - (q-1)*3003**d - 3303**d
            check(diff > 0 and 3000 + 300*delta > h, (q, d, h))
            gaps.append(diff)
    return gaps


def order(n, p):
    out = 0
    while n:
        n //= p
        out += n
    return out


def separate(a, B, u, v, lam, candidates):
    # lambda = (vN-ub)/a is attained exactly for these tests.
    b = B*a
    N, rem = divmod(u*b + lam*a, v)
    check(rem == 0 and b < N and N < min(candidates)**2, (N, b, rem))
    m = 3*B//2
    rows = []
    for p in candidates:
        if b//p != m:
            continue
        if u == v and not 8*p <= 10*(b-m*p) <= 9*p:
            continue
        phi = v*(N//p) - u*(b//p)
        rows.append((p, phi))
    if u > v:
        check(len({x for _, x in rows}) >= 2, ("floors", B, u, v, lam))
    check(rows and any(phi != lam for p, phi in rows), ("witness", B, u, v, lam))
    p, phi = next((p, phi) for p, phi in rows if phi != lam)
    # Four monomials on the tied line and one with a larger projection.
    terms = [(B+4*abs(lam)-t*lam, (3-t)*u, t*v) for t in range(4)]
    i, j, h = terms[0]
    terms.append((i-B, j+1, h))
    check(len({i*a+j*b+h*N for i,j,h in terms}) == 1, "tie")
    orders = [i*order(a,p)+j*order(b,p)+h*order(N,p) for i,j,h in terms]
    check(orders.count(min(orders)) == 1 and orders[-1] > orders[0], "minimum")
    check(all(orders[t+1]-orders[t] == phi-lam for t in range(3)), "step")
    return 1


def merged(a, B, candidates):
    # b! + N! = b! * (1 + (b+1)...N), cancellation only raises the order.
    b = a*B
    p = candidates[len(candidates)//2]
    for gap in (1, 3, 17, 100):
        factor = 1
        for n in range(b+1, b+gap+1):
            factor *= n
        factor += 1
        v = order(b,p)
        while factor % p == 0:
            factor //= p
            v += 1
        check(v > B, "merged")
        check(all((6-j)*B + j*v > 6*B for j in range(1, 7)), "minimum")
    return 4


if __name__ == "__main__":
    a = 2_520_000
    ps = primes(a)
    count = merged_count = 0
    for B in (80, 101, 140):
        for v in range(1, 7):
            for u in range(v, 2*v+1):
                if gcd(u, v) == 1:
                    for lam in ((1, 2, 3) if u == v else (-2, -1, 0, 1, 2)):
                        count += separate(a, B, u, v, lam, ps)
        merged_count += merged(a, B, ps)
    print(f"PASS: {count} separate and {merged_count} merged probes, budget gaps {budgets()}")
