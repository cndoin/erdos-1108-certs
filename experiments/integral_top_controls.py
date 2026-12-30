"""Exact arithmetic controls for the expansion at a common largest index."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt


def check(ok, case):
    if not ok:
        raise ArithmeticError(case)


def order(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def primes(n):
    return [p for p in range(2, n+1)
            if all(p % i != 0 for i in range(2, isqrt(p)+1))]


def probe(N, a, b, c, d, L):
    # Scale all weights by N, so the retained boundary is L*N.
    check((L+1)*(N-max(a,b)) > N, "depth")
    x, y, z = factorial(a), factorial(b), factorial(N)
    divisor = 1
    for p in primes(min(a, b)):
        e = min(L*N*order(a,p)//a, L*N*order(b,p)//b, L*order(N,p))
        divisor *= p**e
    check(z**L % divisor == 0, "top divisor")
    coeff = [Q(1)]
    for i in range(L):
        coeff.append(coeff[-1]*Q(1-2*i, 2*(i+1)))
    by_weight = {}
    exact_edge = 0
    for i in range(L+1):
        for j in range(L+1-i):
            h = L+1-i-j
            for r in range(i+1):
                for s in range(j+1):
                    wt = a*r + b*s + N*h
                    if wt < L*N:
                        continue
                    exact_edge += wt == L*N
                    mono = x**r*y**s*z**h
                    check(mono % divisor == 0, ("monomial", i,j,r,s))
                    val = coeff[i]*coeff[j]*comb(i,r)*comb(j,s)*c**(i-r)*d**(j-s)*mono
                    by_weight[wt] = by_weight.get(wt, 0) + val
    # The square recovers all weights at least (2L+1)*N of the radicand.
    diff = {}
    for i, v in by_weight.items():
        for j, w in by_weight.items():
            diff[i+j] = diff.get(i+j, 0) + v*w
    for i, v in ((N,z), (a,x), (0,c)):
        for j, w in ((N,z), (b,y), (0,d)):
            wt = 2*L*N+i+j
            diff[wt] = diff.get(wt, 0) - v*w*z**(2*L)
    check(all(w < (2*L+1)*N or v == 0 for w,v in diff.items()), "high weights")
    check(any(diff.values()) == ((a,c) != (b,d)), "polynomial identity")
    return exact_edge


if __name__ == "__main__":
    count = edge = 0
    for N in (12, 18, 24, 30):
        for a, b in ((N//3, N//2), (N//2, N//2), (N//2, 2*N//3)):
            for c,d in ((1,1), (1,4), (9,25), (144,144)):
                for L in (6, 8, 10):
                    edge += probe(N,a,b,c,d,L)
                    count += 1
    check(edge > 0, "boundary not exercised")
    print(f"PASS: {count} exact expansions, {edge} terms at the retained boundary")
