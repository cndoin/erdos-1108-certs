"""Exact progression, order and parity controls for the local sieve."""
from itertools import combinations, product
from math import factorial, gcd, prod


def check(test):
    if not test:
        raise ArithmeticError("order pattern check failed")


def order(x, p):
    check(x > 0)
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def progression():
    tests = 0
    primes = [5, 7, 11]
    for a, step in product((1, 130, 10**80+7), (1, 5, 18, 77, 10**10+3)):
        used = [p for p in primes if gcd(p, step) == 1]
        period = prod(used)
        for targets in product((3, 4), repeat=len(used)):
            def matches(j):
                return all((a+j*step+h) % p == 0 for p, h in zip(used, targets))
            starts = [j for j in range(period) if matches(j)]
            check(len(starts) == 1)
            m = a+step*starts[0]
            for p in used:
                slope = step*period//p
                check(slope % p != 0)
                for j in range(9):
                    check((m+step*period*j)//p == m//p+slope*j)
                    tests += 1
    return tests


def subsets(xs):
    for n in range(len(xs)+1):
        yield from combinations(xs, n)


def parity():
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    words = [sum(factorial(j) for j in (m, m+2, m+5)) for m in range(1, 66)]
    chosen = []
    tests = 0
    def odd(x):
        return {p for p in primes if order(x, p) % 2}
    for x in words:
        X = odd(x)
        good = True
        for sub in subsets(chosen):
            y = prod(sub)
            check(odd(x*y) == X ^ odd(y))
            tests += 1
            if len(X ^ odd(y)) < 2:
                good = False
                break
        if good:
            chosen.append(x)
        if len(chosen) >= 8:
            break
    check(len(chosen) == 8)
    check(all(len(odd(prod(T))) >= 2 for T in subsets(chosen) if T))
    return tests


if __name__ == "__main__":
    check(9*101**10 < 128**10)
    check(9*101**10 < 2**20*64**10)
    print("quotient shifts", progression())
    print("product comparisons", parity())
