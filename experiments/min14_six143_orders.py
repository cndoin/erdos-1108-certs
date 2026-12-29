"""Consequences for the original 50 lists and for all orders at d=143."""
from csv import DictReader
from itertools import accumulate
from math import comb, gcd, prod
from pathlib import Path
from sys import argv

import min14_six143 as six
from min14_order1400 import ORDERS, RULES, Y, L, check, iroot, prior, require
from min14_radical143 import check_archives, check_radicals
from min14_sum143 import D, lift
from min14_trace143_orders import OUTPUT as OLD

OUTPUT=Path(__file__).with_suffix('.csv')
H=six.H
K=30*H
C=30030
A,B=325325,384
N=25*10**24
# Each interval uses inclusive endpoints, with a common denominator.
BOXES=[(3,500,2000),(3,939,2000),(4,939,847000)]
HEAD='exponents,original_50,decision,remaining_orders,S3_half,S3_band,S4_band,S4_narrow'


def bounds(word,k,floor):
    """For each comparison yield a direction and (numerator, denominator, power)."""
    w=tuple(map(int,word))
    h=list(accumulate((max(floor,t) for t in prior.floors(w,RULES)),max))
    for i,e in enumerate(w):
        for ordered in (False,True):
            a,b=(len(w)-i,sum(w[i:])) if ordered else (1,e)
            u=[b-a*t for t in w]
            signs=list(accumulate(u[::-1])) if ordered else u
            if min(signs)<0<max(signs):
                continue
            v=[(floor,sum(u))] if ordered else list(zip(h,u))
            p=(1000*C**k)**b*Y**(k*a)*prod(t**(k*max(s,0)) for t,s in v)
            q=(D*Y)**b*prod(t**(k*max(-s,0)) for t,s in v)
            yield min(signs)>=0,p,q,b


def bands(word,floor):
    checks={k:list(bounds(word,k,floor)) for k in (3,4)}
    return tuple(not any(p>q*hi**b if lower else p<q*lo**b
                         for lower,p,q,b in checks[k]) for k,lo,hi in BOXES)


def narrow():
    # 27 and 227. Compare the consecutive tenth powers.
    t=iroot(A*Y//B,10)
    require((N+1)*B*t**10<N*A*Y<(N-1)*B*(t+1)**10,'tenth power')
    # 345. The fourth-power prime contributes more than K^4.
    m=A**3*B**5*Y
    require((29*H)**4*(N-1)**3*N**5<m<K**4*(N-1)**3*N**5,'345')
    # 35 and 355. X=aP, Z=bQ, X^3 Z^5=m.
    limit=10**8
    require((N*limit)**8*(N-1)**3>m*N**3,'difference')
    z=iroot(8**8*m,8)
    require(z**8<8**8*m<(z+1)**8 and z>5*limit,'weighted sum')
    require((z+1)**8-8**8*m>sum(comb(8,j)*(5*limit)**j*(z+1)**(8-j)
                                  for j in range(2,9)),'weighted sum gap')


def checkpoints():
    # First crossing at a completed unit product in each comparison.
    units=six.numbers(six.UNITS.read_bytes(),six.UHEAD)
    ks=[27*H]+[z for z,_,_ in units]
    require(ks==[(72+i)*6*six.W for i in range(9)],'frontiers')
    require(ks[3]**15*(939*2304)**8<Y*65000**8<ks[4]**15*(939*2304)**8,'three orders')
    require(ks[6]**12*65**4*L**3<Y*(2*2304)**4<ks[7]**12*65**4*L**3,'2234 crossing')
    require(ks[7]**16*939*B<1000*A*Y<ks[8]**16*939*B,'excess crossing')
    require(ks[7]**4*(N-1)**3*N**5<A**3*B**5*Y<ks[8]**4*(N-1)**3*N**5,'345 crossing')


def inequalities():
    require(C**3*2304==65*D and C**4*B==A*D and gcd(A,B)==1,'scale')
    require(K==527765581332480 and L==1400*10**18,'floors')
    require(65**4*(29*H)**12*L**3 < (2*2304)**4*Y < 65**4*K**12*L**3,'2234')
    require(1000*A*Y<939*B*K**16 and A*Y>B*(29*H)**16,'excess')
    require(48**7*K**15>Y and C**5>11042*D*48**2,'fifth power')
    # In 234, 2334 and 23334, bound r from the ratio if near 1.
    h,g=9,10**32
    require(2304**6*h**6*Y*65**2*g**2 < g**6*2304**2*(g-h)**2*L**3,'cube gap')
    # Both assignments in 238, with both lifts at S.
    require(33*65*1000<939*2304 and 2*2304<71*65,'prime ratio')
    for u,v in [(3120,462),(390,1848)]:
        require(u**2*v**3==D,'lift')
        require((u**2*Y)**5*(A**2*K**6)**6 >
                (10**61*v**3)**5*(4*B**2*Y)**6,'square larger')
        require(2*u**4*10**88<C**4*L**4,'cube larger')
    narrow()


def report():
    rows=list(DictReader(ORDERS.read_text().splitlines()))
    before=[set() for _ in BOXES]
    after=[set() for _ in BOXES]
    canon=set()
    yield HEAD
    for r in rows:
        code=r['exponents']
        words=r['remaining_orders'].split()
        if r['original_50']=='1':
            canon.update(words)
        for w in words:
            for h,sets in ((27*H,before),(K,after)):
                for slot,ok in zip(sets,bands(w,h)):
                    if ok:
                        slot.add(w)
        values=[sorted(set(words)&slot) for slot in after]
        tight=values[-1] if code in ('237','238') else []
        yield ','.join([code,r['original_50'],r['overall_decision'],r['remaining_orders']]+
                       [' '.join(x) for x in values+[tight]])
    for old,new,drop,counts in zip(before,after,
            ['2234','2234 25233 34233 43233','392 932 572 752'],
            [(57,56,19,18),(57,53,19,16),(17,13,4,2)]):
        require(new<old and old-new==set(drop.split()),'order change')
        require((len(old),len(new),len(old&canon),len(new&canon))==counts,'counts')
    lists=lambda s:{''.join(sorted(w)) for w in s}
    require(lists(after[0]&canon)==lists(after[1]&canon)=={'234','2334','23334'},'cube')
    require(lists(after[2])==set('27 35 227 237 238 345 355'.split()),'seven lists')
    require(after[2]&canon=={'283','823'},'fourth')
    require(not (after[1]&after[2]),'disjoint orders')
    prev=list(DictReader(OLD.read_text().splitlines()))
    require(before[2]=={w for r in prev for w in r['S_band'].split()},'old fourth')
    require({w for w in after[2] if ''.join(sorted(w)) in ('237','238')}==
            set('237 273 327 372 283 823'.split()),'six')


if __name__=='__main__':
    require(len(argv)==1,'no arguments')
    six.check()
    check([])
    check_radicals(check_archives())
    lift()
    checkpoints()
    inequalities()
    require(OUTPUT.read_text().splitlines()==list(report()),'order table')
    print('30H comparisons for S checked. 16 canonical orders at k=3 and two at k=4 in [0.939,2].')
