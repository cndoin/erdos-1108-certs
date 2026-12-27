"""Necessary exponent conditions for the fixed 17 residuals, without abc.

Requires the three coverage checks documented in min14_pair.md.
"""
from math import factorial, gcd
from min14_kernel import OPEN, D, C
from csv import DictReader
from pathlib import Path
from flint import fmpz

LIMITS = ((2,16),(3,14),(5,13),(7,12))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def lower_bound(es, limits=LIMITS):
    # Multiple tests on one prime use max, not a product.
    floors = [10]*len(es)
    for q,t in limits:
        exc = [i for i,e in enumerate(es) if e%q]
        if len(exc)==1:
            j = exc[0]
            floors[j] = max(floors[j],t)
    return (1 << (2*sum(e for e,a in zip(es,floors) if a==10))) * 10**sum(e*a for e,a in zip(es,floors))


def enumerate_patterns(budget, start=2, prefix=()):
    if len(prefix)>=2 and gcd(*prefix)==1:
        yield prefix
    for e in range(start,budget+1):
        yield from enumerate_patterns(budget-e,e,prefix+(e,))


def main():
    require(sum(factorial(i) for i in [14,17,24]) == C*D, 'prefix')
    rows = {}
    for d in OPEN:
        a,rem = divmod(factorial(d),D)
        r = C+a
        require(not rem and gcd(D,r)==1, d)
        # Largest integer h satisfying 10^h < r.
        require(not fmpz(r).is_perfect_power(), d)
        h = len(str(r-1))-1
        require(10**h < r <= 10**(h+1), 'size')
        rows[d] = (r,h)
    require(rows[143][0] == 143*rows[142][0]-142*C, 'adjacent identity')
    require(gcd(rows[143][0],rows[142][0]) == 1, 'coprimality')
    # Store only counts by minimum cost; reuse across the 17 indices.
    top = max(h for _,h in rows.values())
    hist = [dict() for _ in range(4)]
    largest = {}
    max_r = max(r for r,h in rows.values())
    pair = {142:[],143:[]}
    for es in enumerate_patterns(top//10):
        for i in range(4):
            cost = lower_bound(es,LIMITS[:i+1])
            if cost>=max_r:
                break
            hist[i][cost] = hist[i].get(cost,0)+1
        else:
            largest[cost] = max(largest.get(cost,0),len(es))
            for d in pair:
                if cost<rows[d][0]:
                    pair[d].append(es)
    with Path(__file__).with_name('min14_patterns.csv').open() as f:
        old = {int(x['d']):int(x['patterns_at_1e16']) for x in DictReader(f)}
    print('d,previous,rough40_and_square,plus_cube,plus_fifth,plus_seventh,max_distinct')
    for d,(r,h) in rows.items():
        counts = [sum(n for x,n in col.items() if x<r) for col in hist]
        cap = max(n for x,n in largest.items() if x<r)
        if d in pair:
            require(cap==9 and len(pair[d])==counts[-1], d)
            at_cap = {es for es in pair[d] if len(es)==cap}
            require(at_cap=={(2,)*(9-t)+(3,)*t for t in (1,2,3)},at_cap)
        print(d,old[d],*counts,cap,sep=',')


if __name__=='__main__':
    main()
