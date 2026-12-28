"""Check the order of prime exponents and multiplicity of square-cube bases."""
from collections import Counter
from itertools import accumulate, permutations, product
from math import gcd, prod
from pathlib import Path

from min14_cube127 import allocations
from min14_cube6500 import (K, L, Z, NEW, SCAN, TABLE, Y, check_archives,
                           check_radicals, check_scan, prior, report, require)
from min14_powerpairs143 import PAIR_COUNTS
import min14_gap143 as gap


def cost(word):
    return prod(h**e for h,e in zip(accumulate(prior.floors(word,NEW),max),word))


def compositions(rest=15,word=()):
    if len(word)>=2 and gcd(*word)==1:
        yield word
    for e in range(2,rest+1):
        yield from compositions(rest-e,word+(e,))


def independent():
    # No input lists. Build ordered compositions and rederive the bounds
    # via divisors of the gcd of the other exponents. Divide a budget
    # of Y-1 by the largest applicable floor up to each position.
    result = {}
    for w in compositions():
        raw = []
        for i,e in enumerate(w):
            d = gcd(*(w[:i]+w[i+1:]))
            raw.append(max([K]+[h for (m,t),h in NEW.items() if d%m==0 and e%m==t]))
        if prod(h**e for h,e in zip(raw,w)) >= Y:
            continue
        room = Y-1
        for j in reversed(range(len(w))):
            room //= max(raw[:j+1])**w[j]
        result[w] = room>0
    return result


def two_bases(live):
    cap = 1484731239871054494909
    require(cap<K**2 and Z**2*L**3*cap**6 < Y <= Z**2*L**3*(cap+1)**6,'sixth root')
    for t,k,n in [(159845594714484281272661499483874,3,(Z*K**3)**5),
                  (506869115,2,(L*K**2)**5)]:
        require(t**k*Y<n<(t+1)**k*Y,('ratio',t))
    multiple = set()
    for es in live:
        b = tuple(e%2 for e in es)
        a = tuple((e-3*j)//2%3 for e,j in zip(es,b))
        w = tuple((e-2*i-3*j)//6 for e,i,j in zip(es,a,b))
        require(all(2*i+3*j+6*k==e and k>=0 for e,i,j,k in zip(es,a,b,w)),es)
        require(sum(w)<=1,es)
        if sum(w):
            multiple.add(es)
        predicted = {tuple(j+2*(k-t) for j,k,t in zip(b,w,d))
                     for d in product(*(range(k+1) for k in w))}
        require(predicted==set(allocations(es)),('allocations',es))
    require(multiple=={(2,3,6),(2,3,8),(2,3,9),(2,2,3,6),(2,3,3,6),(2,5,6)},'twice')
    return multiple


def audit():
    check_scan(SCAN)
    live = check_archives()
    check_radicals(live)
    require(TABLE.read_text().splitlines()==list(report(live)),'previous 50 rows')
    require(Y==gap.Y and set(gap.GAPS)==set(PAIR_COUNTS),'weighted-sum scope')
    multiple = two_bases(live)
    decisions = {w:cost(w)<Y for es in live for w in set(permutations(es))}
    require(independent()==decisions,'ordered enumeration')
    for family,total,left,last in [(None,511,432,{2:160,3:155,4:41,5:60,7:16}),
                                   ((2,3),265,205,{2:88,3:92,4:25})]:
        part = {w:v for w,v in decisions.items() if family is None or prior.family(w)==family}
        require((len(part),sum(part.values()))==(total,left),('totals',family))
        require(Counter(w[-1] for w,v in part.items() if v)==last,'largest')
    rows = ['exponents,canonical_23,square_cube_assignments,rejected_orders,remaining_orders']
    forced = set()
    for es in sorted(live,key=lambda es:(len(es),es)):
        require(max(es)<=9 and prior.family(es)==prior.family(es[::-1]),es)
        ws = sorted(set(permutations(es)))
        good = [w for w in ws if decisions[w]]
        require(good,es)
        if len(good)==1:
            forced.add(good[0])
        def codes(words):
            return ' '.join(''.join(map(str,w)) for w in words)
        fields = [codes([es]),str(int(prior.family(es)==(2,3))),str(1+(es in multiple)),
                  codes(w for w in ws if not decisions[w]),codes(good)]
        rows.append(','.join(fields))
    require(forced=={(7,3),(2,2,2,2,5),(3,3,3,4),(3,3,3,3,2)},'unique orders')
    return rows


if __name__=='__main__':
    require(audit()==Path(__file__).with_suffix('.csv').read_text().splitlines(),'orders')
    print('61 lists, 511 orders -> 432. Canonical 30 lists, 265 orders -> 205.')
    print('55 lists with one square-cube assignment, 6 with two.')
