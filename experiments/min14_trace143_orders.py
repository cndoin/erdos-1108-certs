"""Joint radical and square-cube bounds for the fixed residual at d=143."""
from collections import Counter
from csv import DictReader
from fractions import Fraction as Q
from itertools import accumulate
from math import comb, gcd, prod
from pathlib import Path
from sys import argv

import min14_centers143 as centers
import min14_order1400 as m
from min14_order1400 import K, L, RULES, Y, iroot, prior, require
from min14_trace143 import CASES, RUNS, parameters

OUTPUT=Path(__file__).with_suffix('.csv')
LO,HI=Q(182,1000),Q(1004,1000)
NARROW=[10**23,10**33,10**33]
WIDE=['72 35 53 227 237 273 327 372 723 732 823 345 354 435 453 534 543',
      '72 35 227 237 273 327 372 283 823 392 932 572 752 345 354 435 553']
SMALL=['273 372 823','237 273 327 372 283 823 392 932 572 752']


def band(w,c,d):
    h=list(accumulate(prior.floors(w,RULES),max))
    for j in range(len(w)):
        for ordered in (False,True):
            a,b=(len(w)-j,sum(w[j:])) if ordered else (1,w[j])
            u=[b-a*e for e in w]
            signs=list(accumulate(u[::-1])) if ordered else u
            if ordered:
                factor=Q(K)**sum(u)
            else:
                factor=prod(Q(x)**v for x,v in zip(h,u))
            value=Q(c**4,d*Y)**b*Y**(4*a)*factor**4
            if min(signs)>=0 and value>HI**b:
                return 'above'
            if max(signs)<=0 and value<LO**b:
                return 'below'
    return 'band'


def narrow_checks(c,d,N):
    g=gcd(c**4,d)
    a,b=c**4//g,d//g
    # 27 and 227. T=aY/(b*r^10).
    t=iroot(a*Y//b,10)
    require((N+1)*b*t**10<N*a*Y<(N-1)*b*(t+1)**10,'tenth')
    # 35, 345 and 355. T=aP/(bQ), Y >= P^3 Q^5.
    if c==1:
        # Only 345 here. 35 is handled separately below.
        require(K**4*(N-1)**3*N**5>Y,'345')
        # 35. If |p/r-1|<=1/N then r <= 2*10^29 and |p-r|<=2*10^6.
        # Apply the integral weighted sum at 3p+5r.
        require((2*10**29)**8*(N-1)**3>Y*N**3,'35 size')
        z=iroot(8**8*Y,8)
        R=2*10**6
        require(z>5*R and z**8<8**8*Y<(z+1)**8,'35 root')
        require((z+1)**8-8**8*Y > sum(
            comb(8,j)*(5*R)**j*(z+1)**(8-j) for j in range(2,9)),'35 sum')
        # Same side of r in 237 implies |p^2 q/r^3-1| >= 1/r.
        require((N-1)*K**2*N**9>Y,'237 size')
    else:
        require((N-1)**3*N**5>Y*a**3*b**5,'scaled ratio')


def joint():
    n=12
    t=iroot(Y,n)
    h=3*centers.L
    require((n,t-h,t-2*centers.L) in centers.segments(True) and
            (n,t+2*centers.L,t+h) in centers.segments(True),'center')
    eps=Q(2556,10**11)
    require((t-h)**n<(1-eps)*Y and (t+h+1)**n>(1+eps)*Y,'joint gap')
    r=Q(51,10**10)
    require(1-eps<(1-r)**5<(1+r)**5<1+eps,'simultaneous')
    require((L*K**2)**6>Y*10**17,'squarefree')
    require(LO**3*K**16>Y and HI**2*Y<L**11,'823')
    require(Q(996,1000)**3*K**16>Q(358,100)**4*Y,'prime ratio')
    require(K**20>10**60*Y and HI*10**84<L**4,'two extreme assignments')


def report():
    rows=list(DictReader(m.ORDERS.read_text().splitlines()))
    out=['exponents,original_50,decision,Y_band,F_band,S_band,Y_narrow,F_narrow,S_narrow']
    for i,((c,d,_),(H,G,_)) in enumerate(zip(CASES,RUNS)):
        parameters(c,d,H,G)
        narrow_checks(c,d,NARROW[i])
    wide=[set() for _ in CASES]
    narrow=[set() for _ in CASES]
    middle=set()
    canonical=set()
    count=Counter()
    for row in rows:
        code=row['exponents']
        fields=[code,row['original_50'],row['overall_decision']]
        sets=[[] for _ in range(6)]
        for s in row['remaining_orders'].split():
            if fields[1]=='1':
                canonical.add(s)
            for i,(c,d,_) in enumerate(CASES):
                state=band(tuple(map(int,s)),c,d)
                count[i,state]+=1
                if state!='band':
                    continue
                wide[i].add(s)
                sets[i].append(s)
                if code in ('27','227','35','345','355'):
                    continue
                if i==0 and code=='237' and s[1]!='7':
                    continue
                narrow[i].add(s)
                sets[i+3].append(s)
        middle.update(row['remaining_middle_orders'].split())
        out.append(','.join(fields+[' '.join(v) for v in sets]))
    for i in range(3):
        require(wide[i]==set(WIDE[bool(i)].split()),('band',i))
        require(narrow[i]==set(SMALL[bool(i)].split()),('narrow',i))
        require(sum(v for (j,_),v in count.items() if j==i)==422,'orders')
    require(len(canonical)==200 and canonical&wide[0]=={'823'},'canonical')
    require(len(middle)==60 and middle&wide[0]==set(
        '237 273 327 372 723 732 345 354 435 453 534 543'.split()),'balanced')
    require(middle&narrow[0]=={'273','372'},'balanced narrow')
    return out


if __name__=='__main__':
    require(len(argv)<=2,'optional long factorial replay')
    centers.fixed(Path(argv[1]) if len(argv)==2 else None)
    centers.join(centers.read(centers.CORE,False),centers.read(centers.EDGES,True))
    m.check([])
    joint()
    require(report()==OUTPUT.read_text().splitlines(),'table')
    print('422 orders. Fourth-power band: 17 per scale. Narrow: 3, 10, 10.')
    print('Canonical band for Y: 823. No change in global lists or orders.')
