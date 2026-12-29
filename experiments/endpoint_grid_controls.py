"""Exact endpoint and Legendre row controls for RECIPROCAL_PRIME_GRID.md."""

from itertools import combinations
from math import isqrt


def check(condition, case):
    if not condition:
        raise ArithmeticError(case)


def cross(e, x, i, j, b):
    return (e[j]-e[b])*(x[i]-x[b]) - (e[i]-e[b])*(x[j]-x[b])


def legendre(a, p):
    total = 0
    while a:
        a //= p
        total += a
    return total


def data_case(p, d, k, left, positive):
    # Use a repeated base-p digit. Every reciprocal power has the same
    # endpoint correction to a vector affine in the exponent.
    step = (p-1)//(4*k*k)
    digit = p-1-step if left else (p-1)//k+step
    m = digit*((p**d-1)//(p-1))
    first = int(positive)
    e = list(range(first, k+1))
    a = [max(1, i*m) for i in e]
    n = a[-1]
    check(p**d < n < p**(d+1), (p, d, k, n))
    b = 0 if left else len(a)-1
    sign = -1 if left else 1
    rows = [[x//(p**h) for x in a] for h in range(1, d+1)]
    v = [legendre(x, p) for x in a]
    check([sum(col) for col in zip(*rows)] == v, "Legendre")
    count = 0
    for i, j in combinations([i for i in range(len(a)) if i != b], 2):
        correction = e[i]-e[j]
        for row in rows:
            check(cross(e, row, i, j, b) == correction, (p, d, k, sign, row, e))
        check(cross(e, v, i, j, b) == d*correction != 0, "slope")
        count += 1
    return count


def large_case(p, d):
    # Deliberately move an intermediate index away from affine agreement.
    n = 2*p**d
    a, e = [1, n//3, n], [0, 1, 2]
    rows = [[x//(p**h) for x in a] for h in range(1, d+1)]
    A = cross(e, a, 0, 1, 2)
    Fs = [cross(e, row, 0, 1, 2) for row in rows]
    check(abs(A) >= 8*d*p, "large")
    for h, F in enumerate(Fs, 1):
        check(abs(A-p**h*F) < 8*p**h, "floor error")
    check(A*sum(Fs) > 0, "sign")


def signed_prefix(p):
    # Compute small normalized group sums modulo p independently.
    count = 0
    for a in range(1, p+1):
        term, partial = 1, 1
        for i in range(1, 3*p+6):
            term = term*(a+i) % p
            if i < p:
                partial = (partial + (-1)**i*term) % p
            elif i == p:
                locked = partial
            if i >= p:
                partial = (partial + (-1)**i*term) % p
                check(partial == locked, (p, a, i))
                count += 1
    return count


def main():
    slopes = large = 0
    for p in (1009, 2003, 3001):
        check(all(p % q for q in range(2, isqrt(p)+1)), p)
        for d in range(1, 10):
            for k in range(3, 10):
                for left, positive in ((False, False), (False, True), (True, False)):
                    slopes += data_case(p, d, k, left, positive)
            if d >= 2:
                large_case(p, d)
                large += 1
    signed = sum(signed_prefix(p) for p in (5, 7, 11, 13, 17, 19, 23, 29))
    print(f"PASS: {slopes} endpoint comparisons, {large} large cases, {signed} prefix steps")


if __name__ == "__main__":
    main()
