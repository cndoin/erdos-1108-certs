"""Check the square of the gcd in the cut inequality by integer division."""
from math import gcd, prod


def check(test):
    if not test:
        raise ArithmeticError("cut exponent check failed")


def support(x):
    primes = set()
    d = 2
    while d*d <= x:
        if x % d == 0:
            primes.add(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        primes.add(x)
    return primes


def controls():
    trials = larger = sharp = 0
    factors = {n: support(n) for n in range(1, 801)}
    for b in range(1, 401):
        for M in range(1, b+1):
            if b % M:
                continue
            for a in range(1, 141):
                g = gcd(a, M)
                d = gcd(a, b)
                fresh = (factors[a] | factors[b]) - factors[M] - factors[a+b]
                R = prod(fresh)
                P = prod(p for p in fresh if a*b % (p*p))
                left = M*d*d*R*R
                right = a*b*g*P
                check(right % left == 0)
                check((a*b) % (M*g*P*(d//g)**2) == 0)
                primitive = factors[a//d] | factors[b//d] | factors[(a+b)//d]
                check(primitive <= fresh | factors[M] | factors[a+b])
                larger += d > g
                sharp += left == right and d > g
                trials += 1
    return trials, larger, sharp


if __name__ == "__main__":
    print("cuts, enlarged gcd, and equality with enlarged gcd", controls())
