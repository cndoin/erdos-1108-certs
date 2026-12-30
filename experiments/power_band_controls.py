"""Exact crossing and multiplier tests for docs/ALL_POWER_BANDS.md."""

from itertools import combinations, product
from math import factorial, gcd, isqrt, prod


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def valuation(n, p):
    check(n != 0, "zero input")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def legendre(m, p):
    v = 0
    while m:
        m //= p
        v += m
    return v


def bands():
    primes = [p for p in range(2, 43) if all(p % d for d in range(2, isqrt(p)+1))]
    fac = list(map(factorial, range(43)))
    tests = rejected = 0
    for m, D in product(range(2, 27), range(2, 11)):
        crossing = [p for p in primes if p > D and m//p < (m+D)//p]
        for p in crossing:
            check(fac[m+D]//fac[m] % p == 0, (m, D, p))
            check(valuation(fac[m], p) == legendre(m, p), "order")
        tail = (m+D, m+D+2)
        for off in range(1, D):
            for signs in product((-1, 1), repeat=3):
                A = fac[m] + signs[0]*fac[m+off]
                F = abs(A + signs[1]*fac[tail[0]] + signs[2]*fac[tail[1]])
                P = abs(A)//fac[m]
                for q in (2, 3, 4, 6, 17, 1000):
                    chosen = [p for p in crossing if legendre(m, p) % q]
                    bad = prod(p for p in chosen if valuation(F, p) % q)
                    check((P*bad) % prod(chosen) == 0, (m, D, q, signs))
                    bound = 2*(m+off)**off
                    check(P <= bound, "prefix")
                    if prod(chosen) > bound:
                        check(bad > 1, "false rejection")
                        rejected += 1
                    tests += 1
    check(0 < rejected < tests, "missing controls")
    return tests, rejected


def vertex():
    # The only three-term polynomials with no simple root have
    # middle exponent half the top and zero quadratic discriminant.
    tests = possible = 0
    for a, b in combinations(range(1, 13), 2):
        for u, v, w in product(range(1, 7), repeat=3):
            # Compare the necessary equalities for a repeated root
            # over C, eliminating xi from the two derivative relations.
            g = gcd(a, b)
            repeated = ((-b*u)**(b//g) * ((b-a)*w)**(a//g)
                        == (a*u)**(a//g) * ((b-a)*v)**(b//g))
            no_simple = repeated and b == 2*g
            check(no_simple == (b == 2*a and v*v == 4*u*w), (a,b,u,v,w))
            possible += no_simple
            tests += 1
    check(possible > 0, "missing trinomials")
    return tests, possible


if __name__ == "__main__":
    tested, excluded = bands()
    triples, repeated = vertex()
    print(f"PASS: {tested} signed band tests, {excluded} strict exclusions, "
          f"{triples} trinomials, {repeated} without a simple root")
