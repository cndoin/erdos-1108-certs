"""Check all 909 rows by a different exponent test and compare actual integers."""
import csv
from math import prod, gcd, factorial
from pathlib import Path
from collections import Counter
ROOT = Path(__file__).parent
D = 2**11*3**5*5**2*7**3*11**3*13**2


def estimate(es):
    limits = []
    for j,e in enumerate(es):
        g = gcd(*(es[:j]+es[j+1:]))
        lower = 40_000_000_000
        for q,t in ((2,18),(3,16),(5,16),(7,15),(11,13),(13,13)):
            if g%q==0:
                lower = max(lower,10**t)
        for q,s,t in ((5,4,17),(7,5,17),(9,4,18)):
            if g%q==0 and e%q==s:
                lower=max(lower,10**t)
        limits.append(lower**e)
    return prod(limits)


def replay(path):
    expected = set()
    with (ROOT/'min14_pair_list.csv').open() as f:
        for row in csv.DictReader(f):
            for d in (142,143):
                if row['passes_'+str(d)]=='1':
                    expected.add((d,tuple(map(int,row['sorted_exponents'].split()))))
    sums={d:sum(factorial(i) for i in (14,17,24,d)) for d in (142,143)}
    passed = Counter()
    seen = set()
    with path.open() as f:
        for row in csv.DictReader(f):
            d = int(row['d'])
            es = tuple(map(int,row['exponents'].split()))
            p = estimate(es)
            ok = p*D<sums[d]
            if (d,es) in seen or p!=int(row['coefficient'])*10**int(row['power_of_ten']) or int(row['passes'])!=int(ok):
                raise ValueError((d,es))
            seen.add((d,es))
            if ok:
                passed[d]+=1
    if expected!=seen or len(seen)!=909:
        raise ValueError('coverage')
    return passed


if __name__=='__main__':
    print(replay(ROOT/'min14_joint_patterns.csv'))
