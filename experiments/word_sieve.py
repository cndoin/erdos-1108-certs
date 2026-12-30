"""Small independent controls for the per-word moment sieve."""
from itertools import combinations, product
from math import comb, factorial, prod


def check(test):
    if not test:
        raise ArithmeticError("word sieve check failed")


def evaluate(word, h):
    return 1+sum(w*(-1)**j*factorial(h-1)//factorial(h-1-j)
                 for j, w in enumerate(word[:h-1], 1))


def prefix_test():
    H = 7
    primes = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    tests = removed = 0
    for word in product((-1, 0, 1), repeat=H-1):
        E = [evaluate(word, h) for h in range(3, H+1)]
        check(all(x and x % (h-1) == 1 and abs(x) <= 3*factorial(h-1)
                  for h, x in enumerate(E, 3)))
        for p in primes:
            if prod(E) % p == 0:
                removed += 1
                continue
            for h in range(3, H+1):
                m = 3*p-h
                for t in (-1, 0, 1):
                    D = 1+sum(w*factorial(m+j)//factorial(m)
                              for j, w in enumerate((*word, t), 1))
                    check(D % p == E[h-3] % p != 0)
                    tests += 1
    return tests, removed


def incidences():
    primes = (5, 7, 11, 13, 17, 19, 23)
    tests = 0
    for q in range(1, 6):
        hits = []
        for m in range(50, 850):
            f = factorial(m)
            def ok(p):
                n, t = f, 0
                while n % p == 0:
                    n //= p
                    t += 1
                return t % q == 0
            hits.append({p for p in primes if (-m) % p in (3, 4) and ok(p)})
        for k in range(1, 6):
            count = sum(set(J) <= T for T in hits for J in combinations(primes, k))
            check(count == sum(comb(len(T), k) for T in hits))
            for a in range(1, 8):
                check(sum(len(T) >= a+k for T in hits)*a**k <= factorial(k)*count)
                tests += 1
    return tests


def constants():
    check(4*3*101**10 < 130**10)
    check(4*3*101**10 < 2**20*65**10)
    # An entirely rational test of the loss in the lower-tail bound.
    # e^(99/4) > (1+99/(4*10000))^10000.
    check(3*4*4**75*40000**10000 < 3**75*40099**10000)


if __name__ == "__main__":
    constants()
    print("locked offsets and removed word-prime pairs", prefix_test())
    print("event bounds", incidences())
