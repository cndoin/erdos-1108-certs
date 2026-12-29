"""Arithmetic checks for docs/OFFSET_DIVISORS.md."""
from math import factorial, prod


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def factors(n):
    d = 2
    while d*d <= n:
        a = 0
        while n % d == 0:
            n //= d
            a += 1
        if a:
            yield d, a
        d += 1
    if n > 1:
        yield n, 1


def vfact(m, p):
    total = 0
    while m:
        m //= p
        total += m
    return total


def digit_sum(m, p):
    total = 0
    while m:
        total += m % p
        m //= p
    return total


def divisors(n):
    result = [1]
    for p, e in factors(n):
        result += [d*p**i for d in result for i in range(1, e+1)]
    return result


def locked_orders():
    tests = corrections = 0
    for m in range(4, 5001):
        for h in range(3, 14):
            for p, e in factors(m+h):
                if p <= h+1 or p > m:
                    continue
                v = vfact(m, p)
                require(vfact(m+h, p) == v+e, (m, p, h))
                for t in range(e):
                    for k in divisors(v+t):
                        if k < max(2, digit_sum(m, p)):
                            continue
                        require(((m-1)//k) % (p-1) == 0, (m, p, t, h, k))
                        tests += 1
                        corrections += t != 0
    return tests, corrections


def charges():
    checks = 0
    for m in (10**4, 10**6, 10**8, 10**9):
        for H in range(3, 19):
            small = {}
            for h in range(3, H+1):
                for p, e in factors(m+h):
                    if p <= H+1:
                        small.setdefault(p, []).append((e, h))
            discard = {max(r)[1] for r in small.values()}
            cost = prod(p**e for p, row in small.items() for e, h in row
                        if h not in discard)
            require(factorial(H) % cost == 0, (m, H, cost))
            checks += 1
    return checks


if __name__ == "__main__":
    print("divisor checks, positive corrections:", locked_orders())
    print("small-prime charges:", charges())
