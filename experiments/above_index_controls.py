"""Finite controls for docs/ABOVE_INDEX_SIEVE.md.

Run with python -B -S -O. No external dependencies, no asymptotic claim.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod
from cmath import exp, pi


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def masks(values):
    out = [frozenset()]
    for x in values:
        out += [A | {x} for A in out]
    return out


def sumsets():
    tested = 0
    for d in range(2, 13):
        # For 11 and 12 take the iterated sumsets and a sample of X.
        units = [a for a in range(1, d) if gcd(a, d) == 1]
        starts = masks(range(1, d)) if d < 11 else masks(range(1, 5))
        for V in masks(units):
            A = V | {0}
            for S in starts:
                X = S | {0}  # translations reduce the general case to this.
                sums = {(x+a) % d for x in X for a in A}
                require(len(sums) >= min(d, len(X)+len(A)-1), 'sumset')
                if V and len(X) < d:
                    x = next(x for x in X if any((x+a) % d not in X for a in A))
                    Y = X | {(x+a) % d for a in A}
                    B = {a for a in A if (a+x) % d in X}
                    require(0 in B and B < A and len(Y)+len(B) == len(X)+len(A), 'transform')
                    require({(y+b) % d for y in Y for b in B} <= sums, 'inclusion')
                tested += 1
    # Without the unit restriction the claim would fail.
    require(len({(i+j) % 6 for i in (0, 3) for j in (0, 3)}) < 3, 'negative control')
    print('Sumsets including composite groups:', tested)


def primes_to(n):
    return [p for p in range(2, n+1) if all(p % j for j in range(2, isqrt(p)+1))]


def collisions():
    N, L, K = 12, 6, 3
    primes = [p for p in primes_to(31) if p > N]
    moduli = set(primes)
    for _ in range(K-1):
        moduli |= {m*p for p in primes for m in moduli}
    for start in range(1, N-L+2):
        vals = [sum(factorial(j) for j in J)
                for J in combinations(range(start, start+L), L//2)]
        H = comb(L, L//2)
        require(len(set(vals)) == H, 'nonzero differences')
        lhs = 0
        for d in moduli:
            count = Counter(v % d for v in vals)
            require(4*max(count.values()) <= 3*H, 'atom')
            lhs += sum(x*x for x in count.values())
        rhs = H*len(moduli)
        for x in vals:
            for y in vals:
                if x == y:
                    continue
                delta, rem = divmod(abs(x-y), factorial(start))
                require(rem == 0 and 0 < delta <= 2*N**(L-1), 'normalized difference')
                rhs += sum(delta % d == 0 for d in moduli)
        require(lhs == rhs <= H*len(moduli)+H*(H-1)*(L+1)**K, 'collision accounting')
    print('Exact collision controls:', len(moduli), 'moduli per interval')


def angular(x):
    return x - round(x)


def amplification():
    # A deliberately large modulus ensures nontrivial small-phase units.
    d, L, k = 47053, 4, 3  # 211*223
    weights = [factorial(j) for j in range(1, L+1)]
    A = {0}
    for a in range(1, d):
        if gcd(a, d) != 1:
            continue
        # Any successful centering suffices, not necessarily a minimizer.
        beta = Q(-a*weights[0], d)
        energy = sum(angular(Q(a*w, d)+beta)**2 for w in weights)
        if k*k*L*energy <= Q(1, 10000):
            A.add(a)
    require(len(A) >= 3, 'nontrivial amplification fixture')
    S = {0}
    for _ in range(k):
        S = {(x+a) % d for x in S for a in A}
    sums = [sum(J) for J in combinations(weights, L//2)]
    for a in S:
        amp = sum(exp(2j*pi*((a*x) % d)/d) for x in sums)/len(sums)
        require(abs(amp)**2 > 0.9, 'large Fourier mass')
    counts = Counter(x % d for x in sums)
    C = Q(d*sum(t*t for t in counts.values()), len(sums)**2)
    require(1+k*(len(A)-1) <= len(S) <= Q(10, 9)*C and 4*C <= 3*d, 'amplification')
    print('Centered frequencies and amplified set:', len(A)-1, len(S))


def fixed_size():
    N = 8
    terms = [factorial(j) for j in range(1, N+1)]
    for d in (11, 121, 143):
        require(Counter(d//gcd(j, d) for j in range(1, d)) ==
                Counter(m for m in range(2, d+1) if d % m == 0
                        for u in range(1, m) if gcd(u, m) == 1), 'frequency decomposition')
        for r in range(1, N):
            rows = list(combinations(terms, r))
            a = r/N
            for h in (1, d//2, d-1):
                phase = lambda x: exp(2j*pi*((h*x) % d)/d)
                actual = sum(phase(sum(J)) for J in rows)/len(rows)
                # Exact coefficient extraction by a discrete Fourier sum
                # of length N+1, evaluated in double precision.
                calc = 0j
                for t in range(N+1):
                    z = exp(2j*pi*t/(N+1))
                    calc += z**(-r)*prod(1-a+a*z*phase(w) for w in terms)
                calc /= (N+1)*comb(N, r)*a**r*(1-a)**(N-r)
                require(abs(actual-calc) < 1e-10, 'cardinality transform')
    print('Fixed-size Fourier extraction and reduced denominators passed')


if __name__ == '__main__':
    sumsets()
    collisions()
    amplification()
    fixed_size()
