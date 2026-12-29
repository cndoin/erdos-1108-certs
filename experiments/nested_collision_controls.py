"""Exact finite controls for docs/NESTED_COLLISION_SIEVE.md.

These checks use small auxiliary alphabets, not the asymptotic cutoff.
No third-party packages required. Run with python -B -S -O.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, isqrt, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def constants():
    # Rational upper bounds for e and log 2; lower bound log(3.8)
    # from the atanh series with positive terms.
    upper_e = sum(Q(1, factorial(i)) for i in range(10)) + Q(11, 10*factorial(10))
    check(147 < (Q(2718,1000))**5, 'log(147e)<6')
    check(sum(Q(1, factorial(i)) for i in range(10)) > Q(2718,1000), 'lower e')
    check(upper_e < Q(2719,1000), 'upper e')
    check(sum(Q(7,10)**i/factorial(i) for i in range(5)) > 2, 'log 2')
    log38 = 2*sum(Q(7,12)**(2*i+1)/(2*i+1) for i in range(9))
    K, eta = Q(38,1000), Q(1,100)
    check(K*(log38-1) > Q(12,1000) > eta, 'Bonferroni exponent')
    cost = K*(6+Q(7,10))+eta
    loss = Q(1,2)-Q(1,16)-eta-(eta+Q(1,4))/2
    check(cost < Q(265,1000) and loss == Q(2975,10000), 'frequency cost')
    check(cost-loss+eta < -Q(1,50), 'aggregate discrepancy')
    check(36*Q(1,16)>2 and 32*100**2 < 1000**2, 'diagonal and phase')
    print('Rational cost bound, amplification exponent:', cost, loss)


def profiles():
    tests = 0
    for n in product(range(5), repeat=6):
        if not any(n):
            continue
        w = 0
        cap = 0
        count = 1
        for i, t in enumerate(n):
            w += (1 << i)*t
            if t:
                m = 73*w//(1 << i)
                cap += m
                count *= comb(m+t-1, t)
        k = sum(n)
        check(cap <= 146*k and count <= comb(147*k, k), 'profile cost')
        tests += 1
    print('Profiles checked:', tests)


def collision(sums, d):
    return Q(sum(v*v for v in Counter(a % d for a in sums).values()), len(sums)**2)


def fixtures():
    # Two classes of prime divisors above N, repeated factors included.
    # The shorter prefixes are nested. Exact small-window analogue of
    # the recursion uses the actual diagonal probability instead of 1.
    n = 24
    primes = [p for p in range(n+1, 950)
              if all(p % j for j in range(2, isqrt(p)+1))]
    classes = [[p for p in primes if p < n*n], [p for p in primes if p >= n*n]]
    checks = 0
    for start in (12,13,14):
        sums = [[0]]
        for h in range(5):
            j = start+2*h
            weight = j*factorial(j)//factorial(start)
            values = [a+b*weight for a in sums[-1] for b in range(4)]
            check(len(set(values)) == len(values), 'digit injection')
            check(max(values) <= 4*n**(2*(h+1)), 'size')
            sums.append(values)
        for p in [29,31,37,577,587,29*31,31**2,29*577]:
            probs = [collision(a,p) for a in sums]
            check(all(x>=y for x,y in zip(probs,probs[1:])), 'monotone collision')
        small = classes[0][:8]
        large = classes[1][:7]
        for t,u in product(range(3),range(1,3)):
            prev = [prod(row) for row in combinations_with_replacement(small,t)]
            new = [prod(row) for row in combinations_with_replacement(large,u)]
            before = sum(collision(sums[t],d) for d in prev)
            full = sums[t+u]
            after = sum(collision(full,d*q) for d in prev for q in new)
            diag = Q(len(prev)*len(new), len(full))
            cap = 0
            delta_max = max(full)
            while (n*n)**(cap+1)<=delta_max:
                cap += 1
            factor = comb(cap+u-1,u)
            check(after <= diag+factor*before, 'nested bound')
            checks += 1
    print('Nested collision comparisons:', checks)


if __name__ == '__main__':
    constants()
    profiles()
    fixtures()
