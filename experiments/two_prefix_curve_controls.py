"""Check finite identities and prime intervals in TWO_PREFIX_CURVE."""
from fractions import Fraction as Q
from math import factorial, isqrt


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def power(a, n):
    c = [1]
    for _ in range(n):
        c = mul(c, a)
    return c


def order(n, p):
    if n == 0:
        raise ValueError(n)
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def cost(y, v, ell, count):
    return sum(max(Q(0), min(y/h, v/(ell*h+1))-y/(h+1)) for h in range(1, count+1))


def series_checks():
    total = valuations = 0
    for q in range(2, 13):
        terms = [Q(1)]
        for j in range(1, 14):
            terms.append(terms[-1]*(Q(1, q)-j+1)/j)
            f = power(terms, q)
            check(len(f) == q*j+1 and f[:2] == [1, 1], q, j)
            check(not any(f[2:j+1]), q, j)
            check(f[j+1] == -q*terms[-1]*(Q(1, q)-j)/(j+1) != 0, q, j)
            check((f[-1] < 0) == (q % 2 == 1 and j % 2 == 0), q, j)
            for p in (17, 23, 31):
                if any(c and (c.denominator % p == 0 or c.numerator % p == 0)
                       for c in f[j+1:]):
                    continue
                for h in (1, 2, 3):
                    x = -(p**h)
                    value = sum(c*x**i for i, c in enumerate(terms))**q - 1 - x
                    check(order(value.numerator, p)-order(value.denominator, p) == (j+1)*h)
                    valuations += 1
            total += 1
    check(power([Q(1), Q(1, 2), -Q(1, 8)], 2) == [1, 1, 0, -Q(1, 8), Q(1, 64)])
    return total, valuations


def intervals():
    total = 0
    y, v = Q(1, 3), Q(3, 4)
    d = int(1/y)
    ell = d//2+1
    check(ell == 2)
    partial = [cost(y, v, ell, h) for h in range(4)]
    check([b-a for a, b in zip(partial, partial[1:])] == [Q(1, 12), Q(7, 180), Q(1, 42)])
    check(partial[-1] == Q(46, 315))
    check(4*(v-ell*y) == y)
    check(partial[-1] + y/4 == Q(289, 1260) < 2*(Q(1, 3)+Q(1, 81))/3)
    for d in range(3, 101):
        y = Q(1, d)
        for i in range(1, 51):
            v = Q(50+i, 100)
            check(cost(y, v, d//2+1, 1) > 0, d, v)
            total += 1
    for q in range(2, 41):
        for j in range(1, 21):
            y = Q(1, q*j)
            for i in range(1, 21):
                v = Q(1, q)+i*y/20
                check((cost(y, v, j+1, 16) > 0) == (2*v > (j+2)*y), q, j, v)
                total += 1
    return total


def factorial_intervals():
    primes = [p for p in range(2, 301) if all(p % t for t in range(2, isqrt(p)+1))]
    facts = [factorial(i) for i in range(301)]
    total = excluded = 0
    for a in range(12, 150):
        for p in primes:
            if not (p <= a < p*p):
                continue
            h = a//p
            check(order(facts[a], p) == h)
            for ell in range(2, 7):
                c = (ell*h+1)*p
                if c > 300:
                    continue
                check(order(facts[c], p) >= ell*h+1)
                # A signed later block beginning at c. Higher terms retain
                # at least this prime power after division by a p-unit.
                for b in (facts[c], facts[c]*(c+2), -facts[c]*c):
                    check(order(b, p) > ell*h)
                    total += 1
                if c < p*p:
                    check(order(facts[c-1], p) == ell*h)
                    excluded += 1
    return total, excluded


if __name__ == "__main__":
    print("Truncations, valuations:", series_checks())
    print("Width tests:", intervals())
    print("Tail divisibilities, sharp boundaries:", factorial_intervals())
