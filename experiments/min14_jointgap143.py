"""At 143, compare two perfect powers with every power of the radical."""
from collections import Counter
from csv import DictReader, reader
from fractions import Fraction as Q
from itertools import product, accumulate, combinations
from pathlib import Path
from math import gcd, prod
from sys import argv

import min14_order1400 as orders
import min14_centers143 as centers
import min14_sum143 as full
import min14_tenth143 as tenth
from min14_order1400 import K, Y, L, ORDERS, RULES, prior, require
from min14_powerpairs143 import PAIR_COUNTS
from min14_sum143 import D, iroot
from min14_radical143 import check_radicals, check_archives

ROOT=Path(__file__).resolve().parent
FACTS=ROOT/'min14_jointgap143.csv'
TABLE=ROOT/'min14_jointgap143_orders.csv'
F=65**2*77**3
LIFT=[(1,1,1,1),(65,77,5005,F),(3120,462,30030,D),(390,1848,30030,D)]
EPS={1:Q(51,10**10), F:Q(14,10**11), D:Q(19,10**11)}
GAP={1:10**108,F:10**111,D:10**114}
HEADER='d,numerator,denominator,reverse,lower_exclusive,upper_inclusive,product_mod_Y,inverse_mod_Y'
THEMES=['Y3','Y4','F3','F4','S1_3','S1_4','S2_3','S2_4']
SIZES=[28,14,10,3,9,3,8,2]


def windows():
    for a,b,c,d in LIFT:
        require(a*a*b**3==d and (1-EPS[d])>Q(1,2),'lift')
        require(EPS[d]**2*d*Y>GAP[d]**2,'absolute gap')
        require(a*a*Y*2<b**3*(L*K**2)**6,'squarefree cube base')
        for k,f in [(3,Q(a*b,c)),(4,Q(c,b))]:
            u,v=f.numerator,f.denominator
            center=iroot(d*Y*v**12//u**12,12)
            h=3*centers.L if d==1 else (2**33 if d==F and k==3 else 2**31)
            lo,hi=center-h,center+h
            limit=(1-EPS[d])**5
            require(1<lo<hi<Y and (u*lo)**12<limit*d*Y*v**12 and
                    limit*(u*(hi+1))**12>d*Y*v**12,('separation',d,k,b))
            if d==1:
                require(f==1 and centers.L==2**34 and (12,lo,center-2*centers.L)
                        in centers.segments(True),'twelfth root')
                continue
            yield d,u,v,lo,hi


def intervals(path):
    with Path(path).open() as file:
        header,*rows=reader(file)
    require(header==HEADER.split(','),'interval columns')
    data=iter(rows)
    # The C++ order groups the two third-power targets of S together.
    for d,u,v,lo,hi in sorted(windows(),key=lambda r:(r[0],r[1]==65,-r[1],r[2])):
        ends=[]
        for rev in (0,1):
            for size in (2**16,2**24,2**32,2**34):
                if size>hi-lo:
                    break
                a,b=(hi-size,hi) if rev else (lo,lo+size)
                row=tuple(map(int,next(data,[])))
                require(len(row)==8 and row[:6]==(d,u,v,rev,a,b),'interval layout')
                r,w=row[-2:]
                require(0<r<Y and 0<w<Y and gcd(r,Y)==1 and r*w%Y==1,'unit record')
                if size==2**16:
                    x=1
                    for i in range(a+1,b+1):
                        x=x*i%Y
                    require(x==r,'small product')
                if size==hi-lo:
                    ends.append((r,w))
        require(len(ends)==2 and ends[0]==ends[1],'direction check')
    require(len(rows)==38 and next(data,None) is None,'coverage')


def tenth_check(path):
    lines=Path(path).read_text().splitlines()
    require(lines==[tenth.HEADER,','.join(map(str,[tenth.A,tenth.B,12187122,10588,39,0]))],'tenth archive')
    require(tenth.A**10<Y*(1-EPS[1]) and tenth.B**10*(1-EPS[1])>Y,'tenth window')


def assignments(w):
    for m,n in PAIR_COUNTS:
        opts=[[(i,(e-i*m)//n) for i in range(e//m+1) if (e-i*m)%n==0] for e in w]
        for ab in product(*opts):
            yield m,n,tuple(m*i-n*j for i,j in ab)

def cross(x,y):
    a,b,c=x
    d,e,f=y
    r=b*f-c*e,c*d-a*f,a*e-b*d
    h=gcd(*r)
    if h:
        yield tuple(k//h for k in r)
        yield tuple(-k//h for k in r)

def choices(w,z,k,ordered):
    # Normals to exponent sign changes and to b=0 or c=0.
    lines=list(zip(w,z,[k-e for e in w]))
    if ordered:
        lines=list(zip(*(accumulate(v[::-1]) for v in zip(*lines))))
    lines.extend([(0,1,0),(0,0,1)])
    return sorted({v for x,y in combinations(lines,2) for v in cross(x,y)},key=lambda v:(sum(map(abs,v)),v))

def ratio_bound(a,b,c,k,lift,factor):
    x,y,h,d=lift
    # Bound Y^a times both unscaled monomials to powers b and c.
    P=Y**max(0,a)*y**(3*max(0,b))*x**(2*max(0,-b))*d**max(0,c)*h**(k*max(0,-c))
    Q=Y**max(0,-a)*x**(2*max(0,b))*y**(3*max(0,-b))*h**(k*max(0,c))*d**max(0,-c)
    return P*factor**(abs(b)+abs(c)),Q

def prove(w,z,k,lift,ordered,v):
    a,b,c=v
    u=[a*e+b*i+c*(k-e) for i,e in zip(z,w)]
    if ordered:
        if min(accumulate(u[::-1]))<0:return False
        lower=K**sum(u)
    else:
        if min(u)<0:return False
        lower=prod(t**d for t,d in zip(accumulate(prior.floors(w,RULES),max),u))
    P,Q=ratio_bound(a,b,c,k,lift,2)
    return P<lower*Q

def search(w,z,k,lift):
    for ordered in (True,False):
        for v in choices(w,z,k,ordered):
            if prove(w,z,k,lift,ordered,v):
                return (int(ordered),*v)
    return None

def generate():
    for row in DictReader(ORDERS.read_text().splitlines()):
        for word in row['remaining_orders'].split():
            w=tuple(map(int,word))
            for m,n,z in assignments(w):
                for l,lift in enumerate(LIFT if (m,n)==(2,3) else LIFT[:1]):
                    for k in (3,4,5):
                        yield word,m,n,z,l,k,search(w,z,k,lift)


def report():
    results=[set() for _ in SIZES]
    counts=Counter()
    for word,m,n,z,l,k,p in generate():
        counts[l,k]+=1
        if p is not None:
            continue
        require(k in (3,4),'fifth power')
        if (m,n)!=(2,3):
            require((l,k,m,n)==(0,4,2,5) and word in ('72','227'),'exception')
            require(z==tuple(-3 if i=='7' else 2 for i in word),'tenth exponents')
        slot=results[l*2+k-3]
        require(word not in slot,'single allocation')
        slot.add(word)
    require(counts=={(l,k):439 if l else 512 for l in range(4) for k in (3,4,5)},'coverage')
    require(list(map(len,results))==SIZES,'band counts')
    require({w for w in results[1] if all(e in '27' for e in w)}=={'72','227'},'two fifths')
    yield 'exponents,original_50,decision,'+','.join(THEMES)
    for r in DictReader(ORDERS.read_text().splitlines()):
        words=set(r['remaining_orders'].split())
        cols=[' '.join(sorted(words&s)) for s in results]
        yield ','.join([r['exponents'],r['original_50'],r['overall_decision'],*cols])


def assumptions(replay):
    full.lift()
    centers.fixed(replay)
    centers.join(centers.read(centers.CORE,False),centers.read(centers.EDGES,True))
    orders.check([])
    check_radicals(check_archives())
    require(K**36>2**7*Y and all(c**6>=d for _,_,c,d in LIFT),'sixth powers')
    require(K>2 and Y%8==3,'square radical')


if __name__=='__main__':
    require(len(argv) in (1,4),'optional long, shifted and tenth replays together')
    assumptions(Path(argv[1]) if len(argv)==4 else None)
    intervals(FACTS)
    tenth_check(ROOT/'min14_tenth143.csv')
    if len(argv)==4:
        for src,dest in zip(argv[2:],(FACTS,ROOT/'min14_tenth143.csv')):
            require(Path(src).read_bytes()==dest.read_bytes(),src)
    require(TABLE.read_text().splitlines()==list(report()),'orders')
    print('Supplied replays matched.' if len(argv)==4 else 'Archive only. Run the C++ replays separately.')
    print('All 5487 comparisons checked. Joint gaps for Y, F and S.')
