"""Exact controls for crossed orders, divisors and the forced prefix modulus."""
from itertools import product
from math import factorial, gcd, prod


def check(test):
    if not test:
        raise ArithmeticError("crossing control failed")


def primes_to(n):
    return [a for a in range(2, n+1) if all(a % b for b in range(2, a))]


primes = primes_to(800)


def order(n, p):
    t = 0
    while n:
        n //= p
        t += n
    return t


def digit_sum(n, p):
    t = 0
    while n:
        n, r = divmod(n, p)
        t += r
    return t


def modulus(m, k, d):
    # A prime that enters the exceptional set crosses a multiple of k.
    # Keep exactly the forced part of A_d at all primes.
    factors = []
    seen = set()
    for p in primes:
        if p > m+d:
            break
        v, w = order(m, p), order(m+d, p)
        u = k*((v+k-1)//k)
        factors.append(p**(min(w, u)-v))
        if w <= u or p > m:
            continue
        check(u >= d)
        if p != 2:
            check(u not in seen)
            seen.add(u)
        b = (p-1)*(u//k)
        check(0 < b and b*k < m+d and m <= k*b+digit_sum(m, p))
    return prod(factors), len(seen)


def trials():
    total = hits = 0
    for m in range(2, 351):
        for k in range(2, min(40, m)+1):
            for d in sorted({1, k//2, k}):
                M, s = modulus(m, k, d)
                check((factorial(m+d)//factorial(m)) % M == 0)
                hits += s
                total += 1
    return total, hits


def words():
    total = accepted = 0
    for m in range(2, 44):
        for k in range(2, min(m, 10)+1):
            A = [factorial(m+i)//factorial(m) for i in range(k+1)]
            M, _ = modulus(m, k, k)
            # Independent construction of the least k-th power multiple.
            C = prod(p**(k*((order(m, p)+k-1)//k)) for p in primes if p <= m)
            check(M*factorial(m) == gcd(C, factorial(m+k)))
            bottom = max((s for s in range(k+1) if sum(A[:s]) < M), default=0)
            distinct = set()
            for bits in product((0, 1), repeat=k-1):
                digits = (1,)+bits
                P = sum(a*b for a, b in zip(A, digits))
                total += 1
                if P % M:
                    continue
                accepted += 1
                check(P >= M)
                check(digits[bottom:] not in distinct)
                distinct.add(digits[bottom:])
                # Every continuation has the same divisibility by the gcd.
                for tail in (0, 1, 2, m+k+2):
                    value = (P+tail*A[-1])*factorial(m)
                    check(value % gcd(C, factorial(m+k)) == 0)
    return total, accepted


if __name__ == "__main__":
    print("bands and odd crossings", trials())
    print("words and accepted prefixes", words())
