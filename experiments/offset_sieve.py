"""Checks for the offset sieve. No statistical independence is assumed here."""
from itertools import product
from math import factorial, gcd, comb, prod
from fractions import Fraction


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
        while n % p == 0:
            n //= p
        p += 1
    if n > 1:
        yield n


def val(n, p):
    a = 0
    while n:
        n //= p
        a += n
    return a


def digits(n, p):
    a = 0
    while n:
        n, d = divmod(n, p)
        a += d
    return a


def poly(bits, m):
    t, a = 1, 1
    for j, b in enumerate(bits, 1):
        t *= m+j
        a += t*b
    return a


def offsets():
    identities = pairs = 0
    clean = {}
    for h in range(3, 10):
        pr = {p for m in range(1, 501) for p in factors(m+h) if p > h}
        for bits in product((-1, 0, 1), repeat=h-1):
            e = poly(bits, -h)
            check(e % (h-1) == 1 and 0 < abs(e) <= 3*factorial(h-1), (bits, h))
            pr.difference_update(factors(abs(e)))
            for m in (1, 5, 18, 49, 131, 452):
                d = poly(bits+(1, 0, -1), m)
                check((d-e) % (m+h) == 0, (bits, h, m))
                identities += 1
        clean[h] = pr
    for m in range(1, 501):
        locked = {p for h in clean for p in factors(m+h) if p in clean[h]}
        for p in locked:
            for r in locked:
                a = digits(m, r) - digits(m, p)
                if a <= 0:
                    continue
                g = gcd(val(m, r), val(m, p))
                check(0 < g <= a and a % g == 0, (m, p, r))
                pairs += 1
    return identities, pairs


def expansion():
    # The truncated even expansion is a pointwise upper bound. Also
    # check the exact factorial moments of independent indicators.
    tests = 0
    for hits in range(37):
        for cut in range(0, 38, 2):
            poly_sum = sum(comb(hits, j)*Fraction(-1, 4)**j for j in range(cut+1))
            check(poly_sum >= Fraction(3, 4)**hits, (hits, cut))
            tests += 1
    probs = [Fraction(2, p) for p in (7, 11, 13, 17, 19, 23)]
    mu = sum(probs)
    for k in range(1, 7):
        moment = sum(comb(sum(bits), k) * prod(x if b else 1-x
                     for x, b in zip(probs, bits))
                     for bits in product((0, 1), repeat=len(probs)))
        check(factorial(k) * moment <= mu**k, k)
        tests += 1
    return tests


if __name__ == "__main__":
    print("shifted identities, ordered digit pairs:", offsets())
    print("sieve inequalities:", expansion())
