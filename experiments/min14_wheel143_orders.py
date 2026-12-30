"""At d=143, recompute the orders and bound radical ratios by exact integers."""
from csv import DictReader
from itertools import accumulate
from math import gcd, prod
from pathlib import Path
from sys import argv

import min14_cubetail143_final as previous
import min14_wheel143 as wheel
from min14_cubetail143 import LIMIT, RULES, Y, prior, require
from min14_order1400_tests import words
from min14_six143_orders import A, B, C, D, H, L
from min14_sum143 import lift

K=72*H
RULE={**RULES,(3,1):LIMIT}
OUTPUT=Path(__file__).with_suffix('.csv')
BOXES=((3,500,2000),(3,939,2000),(4,823,850000),(4,939,847000))


def floors(w,k):
    return list(accumulate([max(t,k) for t in prior.floors(w,RULE)],max))


def enumerate_orders():
    # Rebuild from compositions. Give each prime all earlier lower bounds.
    require(K**15<Y<K**16,'weight')
    for w in words():
        room=Y-1
        bound=K
        for i,e in enumerate(w):
            d=gcd(*(w[:i]+w[i+1:]))
            for (m,r),h in RULE.items():
                if d%m==0 and e%m==r:
                    bound=max(bound,h)
            room//=bound**e
        if room:
            require(max(w)<=9 and prod(t**e for t,e in zip(floors(w,K),w))<Y,w)
            yield ''.join(map(str,w))


def vertices(w,h):
    # Relax strict prime ordering in log coordinates. Each vertex has
    # at most one contiguous equal block free of its lower bounds.
    for mask in range(1<<(len(w)-1)):
        cuts=[0]+[i+1 for i in range(len(w)-1) if mask>>i&1]+[len(w)]
        blocks=[(h[j-1],sum(w[i:j]),j-i) for i,j in zip(cuts,cuts[1:])]
        fixed=prod(t**e for t,e,_ in blocks)
        if fixed>Y:
            continue
        R=prod(t**l for t,_,l in blocks)
        for i,(t,e,l) in enumerate(blocks):
            q=fixed//t**e
            if i+1<len(blocks) and Y>q*blocks[i+1][0]**e:
                continue
            # The variable prime value is (Y/q)^(1/e). Return rad(Y)^e.
            yield (R//t**l)**e*Y**l,q**l,e


def bands(w,k):
    points=list(vertices(w,floors(w,k)))
    require(points,('empty relaxation',w,k))
    for j,lo,hi in BOXES:
        above=below=False
        for p,q,e in points:
            a=(1000*C**j)**e*p**j
            b=(D*Y)**e*q**j
            above|=a>=lo**e*b
            below|=a<=hi**e*b
            if above and below:
                break
        yield above and below


def inequalities(live,canonical):
    require(C**4*B==A*D and L==1400*10**18 and K==1266637395197952,'scales')
    require(RULE[2,1]==L,'squarefree floor')
    weight15=set()
    for code in live:
        w=tuple(map(int,code))
        m=max(w)
        # rad(Y)^m = Y times the complementary prime powers.
        r=Y*prod(t**(m-e) for t,e in zip(floors(w,K),w))
        label=''.join(sorted(code))
        if label!='357':
            require(r**5>(8000000*Y)**m,('fifth',code))
        if code in canonical:
            require(C**(5*m)*r**5>(10**39*D*Y)**m,('canonical fifth',code))
            if label not in ('238','239'):
                require(C**(4*m)*r**4>(10**24*D*Y)**m,('canonical fourth',code))
        if sum(w)==15:
            require(sum(e%2 for e in w)==3,'three odd exponents')
            weight15.add(label)
    require(weight15==set('357 2337 2355 3345 22335 23334 222333'.split()),'weight 15')
    require(Y<1077**2*K**15 and 10**43*Y<5702*K**18,'weight 15 ratios')
    require(10**44*D*Y<5629*(462*K**3)**6,'lifted ratio')
    # 357: rad(Y)^5/Y = (p/r)^2.
    require(100**7*Y**2<5402**7*K**30 and Y**2<11032**3*K**30,'357')
    require(C**35*K**30>(470965*D)**7*Y**2 and C**5*8000000>470965*D,'global fifth')
    # 239, then the two sides of 238.
    require(10**7*A*Y<8*B*K**16,'239')
    require((823*B)**3*K**16>(1000*A)**3*Y and (850*B)**2*Y<A**2*L**11,'238')


def report():
    rows=list(DictReader(previous.ORDERS.read_text().splitlines()))
    live=set(enumerate_orders())
    require(live=={w for r in rows for w in r['remaining_orders'].split()},'no global change')
    require(sum(r['original_50']=='1' for r in rows)==50,'original family')
    canonical={w for w in live if all(int(e)%2==0 or int(e)%3==0 for e in w)}
    labels=lambda s:{''.join(sorted(w)) for w in s}
    require((len(labels(live)),len(live),len(labels(canonical)),len(canonical))==(60,420,30,199),'counts')
    inequalities(live,canonical)
    before=[set() for _ in BOXES]
    after=[set() for _ in BOXES]
    yield 'exponents,original_50,remaining_orders,T3_half,T3_band,T4_wide,T4_band'
    for r in rows:
        names=set(r['remaining_orders'].split())
        for name in names:
            require((name in canonical)==(r['original_50']=='1'),'family')
            w=tuple(map(int,name))
            for k,sets in ((30*H,before),(K,after)):
                for ok,slot in zip(bands(w,k),sets):
                    if ok:
                        slot.add(name)
        yield ','.join([r['exponents'],r['original_50'],r['remaining_orders']]+
                       [' '.join(sorted(slot&names)) for slot in after])
    for a,b,n in zip(before,after,[(56,44,18,13),(53,44,16,13),(23,17,4,1),(13,11,2,1)]):
        require(b<a and (len(a),len(b),len(a&canonical),len(b&canonical))==n,'bands')
    require(after[0]==after[1] and after[2]&canonical==after[3]&canonical=={'823'},'canonical bands')


if __name__=='__main__':
    require(len(argv)==1,'no arguments')
    require(wheel.check()==K,'factorial input')
    previous.verify([])
    lift()
    require(OUTPUT.read_text().splitlines()==list(report()),'orders')
    print('72H comparisons checked. Of 199 canonical orders, 13 in T3_half and one in T4_wide.')
