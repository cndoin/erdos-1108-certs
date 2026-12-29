"""Integer polynomial and factorial-interval tests for PRIMITIVE_VERTICES."""
from itertools import product
from math import factorial, gcd, prod


def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def verify(value, *case):
    if not value:
        raise ArithmeticError(case)


def degree_tests():
    # The simple part h need not be squarefree for the finite implication.
    factors = [[a, b] for a in (-3, -1, 1, 2) for b in (-6, -2, 1, 3, 5)]
    tests = drops = 0
    for r, s in product(factors, repeat=2):
        repeated = multiply(multiply(r, r), multiply(multiply(s, s), s))
        for p in (2, 3, 5, 7):
            verify(repeated[-1] % p or repeated[-1] % (p*p) == 0, r, s, p)
        for h in factors + [[1], [1, 0, 0, 2], [-1, 3, 0, -5]]:
            f = multiply(h, repeated)
            for p in (2, 3, 5, 7):
                if f[-1] % (p*p) == 0:
                    continue
                exponents = [i for i, x in enumerate(f) if x % p]
                if not exponents:
                    continue
                drop = len(f)-1-max(exponents)
                verify(drop <= len(h)-1, r, s, h, p)
                tests += 1
                drops += drop > 0
    # A repeated factor really can lose degree if the leading order is 2.
    verify(multiply([1, 2], [1, 2]) == [1, 4, 4])
    return tests, drops


def v(n, p):
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def powerful(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p:
                return False
            while n % p == 0:
                n //= p
        p += 1
    return n == 1


def factorial_tests():
    facts = [factorial(i) for i in range(18)]
    primes = (2, 3, 5, 7, 11, 13, 17)
    total = good = forced = 0
    # Singleton or two-term signed groups. Allow the testing group j
    # above the face minimum l, in which case include a singleton at l.
    for l in range(1, 12):
        for j in range(l, 14):
            for k in range(j+2, 17):
                ps = [p for p in primes if v(facts[l], p) == v(facts[j], p)
                      and v(facts[k], p) == v(facts[l], p)+1]
                for a, b in product((-1, 0, 1), repeat=2):
                    low = abs(facts[j]+a*facts[j+1])
                    high = abs(facts[k]+b*facts[k+1])
                    g = gcd(low, high) if l == j else gcd(facts[l], low, high)
                    d = (low // facts[j])*(high // facts[k])
                    total += 1
                    for p in ps:
                        if d % p:
                            verify(v(high // g, p) == 1, l, j, k, a, b, p)
                            forced += 1
                    if powerful(high // g):
                        verify(d % prod(ps) == 0, l, j, k, a, b)
                        good += 1
    return total, good, forced


if __name__ == "__main__":
    print("Products and positive drops:", degree_tests())
    print("Group pairs, powerful quotients and unit-order witnesses:", factorial_tests())
