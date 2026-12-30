"""Exact divisibility and small factorial progressions. No height theorem in this test."""
from math import factorial, gcd, prod
from collections import defaultdict


def require(ok):
    if not ok:
        raise ArithmeticError("modulus check failed")


def simple(a, primes):
    return prod(p for p in primes if a % p == 0 and a % (p*p) != 0)


def run():
    primes = [n for n in range(2, 601) if all(n % j for j in range(2, n))]
    factors = {a: [p for p in primes if a % p == 0] for a in range(1, 601)}
    sig = {a: simple(a, factors[a]) for a in factors}
    tight = 0
    for M in factors:
        for a in factors:
            g = gcd(M, a)
            r = prod(p for p in factors[a] if M % p)
            b = gcd(sig[M], g)
            require((a*sig[a]) % (r*r*g*b) == 0)
            require((M*a*sig[a]) % (r*r*g*g*sig[M]) == 0)
            require(M*b % (g*sig[M]) == 0)
            tight += int(r*r*g*b == a*sig[a] and b > 1 and r > 1)
    require(tight > 0)
    print(f"modulus-value pairs={len(factors)**2}, tight mixed examples={tight}")

    sums = [0]
    for i in range(1, 14):
        sums += [s+factorial(i) for s in sums]
    require(len(set(sums)) == len(sums))
    count = 0
    for i in range(2, 14):
        M = factorial(i)
        P = prod(p for p in primes if i < 2*p <= 2*i)
        require(P == simple(M, primes))
        rows = defaultdict(set)
        for a in sums:
            g = gcd(a, M)
            B = gcd(P, g)
            rows[a % M].add((g, B))
            require(M*B % (P*g) == 0)
            if a % 2:
                # For 2! and 3! the prime 2 is already included in P.
                extra = i-i.bit_count()-int(P % 2 == 0)
                require((M*B) % (P*g*2**extra) == 0)
            count += 1
        require(all(len(row) == 1 for row in rows.values()))
    print(f"factorial class checks={count}")


if __name__ == "__main__":
    run()
