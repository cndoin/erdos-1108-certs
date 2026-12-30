"""Exact tests of the top-digit coefficient identity for several degrees."""

from itertools import combinations, product
from math import factorial, isqrt, prod


def check(ok, case):
    if not ok:
        raise ArithmeticError(case)


def mul(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i+j] += x*y
    return out


def power(f, n):
    out = [1]
    for _ in range(n):
        out = mul(out, f)
    return out


def identity(k, r, j, scale):
    # f=P*R^k, g=P*S^k, h=P*R^(k-1)*S, with a controlled first difference.
    P = [scale, -2, 1]
    R = [r] + [1]*j + [2]*(j+1)
    S = R.copy()
    S[j] -= 4
    f = mul(P, power(R, k))
    g = mul(P, power(S, k))
    h = mul(mul(P, power(R, k-1)), S)
    A = f[0]
    check(A != 0 and A == g[0] == h[0], "constants")
    B = g[j]-f[j]
    check(B and f[:j] == g[:j] == h[:j], "order")
    check(k*(h[j]-f[j]) == B, "first term")
    E = (g[2*j]-f[2*j])-k*(h[2*j]-f[2*j])
    check(2*k*A*E == (k-1)*B**2, (k, r, j, scale))
    check(((k-1)*B**2) % abs(2*k*A) == 0, "divisibility")


def prefixes():
    # Every prime dividing the full sum and exceeding the minimum must
    # divide the normalized prefix up to, but excluding, its first locked term.
    n = 21
    primes = [p for p in range(2,n+1) if all(p % d for d in range(2,isqrt(p)+1))]
    count = 0
    for indices in combinations(range(1, 17), 4):
        for signs in product((-1, 1), repeat=3):
            terms = [a*factorial(b)//factorial(indices[0])
                     for a,b in zip((1,)+signs, indices)]
            for j, end in enumerate((*indices[1:], n), start=1):
                prefix = sum(terms[:j])
                locked = prod(p for p in primes if indices[0] < p <= end and sum(terms) % p == 0)
                check(prefix and prefix % locked == 0, (indices, signs, j))
                count += 1
    return count


if __name__ == "__main__":
    tests = 0
    for k in range(2, 18):
        for r in (1, 2, -5):
            for j in (1, 2, 3, 7):
                for scale in (1, 12, -13):
                    identity(k, r, j, scale)
                    tests += 1
    print(f"PASS: {tests} coefficient identities and {prefixes()} signed prefixes")
