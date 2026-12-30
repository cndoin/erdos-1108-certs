"""Largest-prime and base bounds for the d=143 sum. Use C++ replays for products."""
from csv import DictReader
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from sys import argv

import min14_ratio143 as prev
from min14_ratio143 import C,D,H,L,LIFTS,ROOT,Y,allocations,bounds,old,require,w
from min14_sum143 import iroot

K=144*H
EXTRA=((6,1,18,24),(6,5,18,24))
JOBS=prev.JOBS+EXTRA
PROG=ROOT/'min14_peak143.csv'
FACTS=ROOT/'min14_peak143_factorials.csv'
UNITS=ROOT/'min14_peak143_units.csv'
ORDERS=ROOT/'min14_peak143_orders.csv'
SEAL='113ac8c67bd026f463be30ad45650f1f8fae172efc4a2993287be72bfa3a11b9'
RECOVERY='ddacecc5ccf9f3b8e13ce98205b54b88038162c70b3096366bc74eb9d158eb7a'
WIDE=(168,234500)
HALF=(500,2000)
WEIGHT15=set('222333 23334 22335 2337 2355 3345 357'.split())


def records(paths=()):
    require(len(paths) in (0,3),'optional long output, 30H folder and progression folder')
    require(prev.records(paths)==108*H,'108H')
    raw=PROG.read_bytes()
    require(sha256(raw).hexdigest()==SEAL and raw.startswith(prev.PROG.read_bytes()),'stream archive')
    extra=(w.HEAD+'\n').encode()+raw[len(prev.PROG.read_bytes()):]
    require(sha256(prev.prefix(extra,4)).hexdigest()==RECOVERY,'recovered prefix')
    if paths:
        require(w.replay(Path(paths[-1]),EXTRA)==extra,'raw streams')
    facts,units=w.reconstruct(raw,JOBS)
    require(facts.startswith(prev.FACTS.read_bytes()) and units.startswith(prev.UNITS.read_bytes()),'108H prefix')
    require(FACTS.read_bytes()==facts and UNITS.read_bytes()==units,'tables')
    expected=w.SMALL+tuple(i*H for i in w.FACTORIAL_KEYS)+(108*H,K)
    require(w.verify_rows(FACTS,expected)==K,'144H factorial')
    added=w.numbers(units,w.old.UHEAD)[-11:]
    require([k for k,_,_ in added]==[108*H+6*t for t in w.keys(18,24,False)],'unit endpoints')
    return K


def peak():
    require(K==2533274790395904 and K**15<Y<36*K**15<K**16,'weight')
    high=iroot(Y,14)
    require(high==41167198360928285 and high>16*K and high**14<Y,'upper end')
    caps=[iroot(Y//K**(15-e),e) for e in (2,3)]
    require(caps==[15063442212808266,8314642565378690] and caps[0]<6*K,'small branch')
    # Locate the first archived endpoint giving a gap of this form.
    ks=[prev.K]+[n for n,_,_ in w.numbers(UNITS.read_bytes(),w.old.UHEAD)[-11:]]
    require([k for k in ks if (high+1)**2*k**13>Y]==[i*H for i in (126,132,138,144)],'crossing')
    require(Y*100**2<595**2*K**15 and Y<4**3*K**15,'base ratios')
    require(C**35*K**30>(9185812*D)**7*Y**2 and C**5*8000000>9185812*D,'fifth')


def inequalities():
    g=Q(C**3,D)
    h=Q(C**4,D)
    lo,hi=[Q(i,1000) for i in WIDE]
    a,b=lo/g,hi/g
    require(5<a<b<K and a*a*K**12*L**3>Y,'exactly one repeated prime')
    require(a*a*K**15>Y and b**4*Y<K**12*L**3,'cube and square bases')
    require(b**5*Y**2<min(K**36,K**33),'common prime')
    # Thresholds on x/y for the two T3 intervals.
    require(a**5*K**15>Q(596,100)**3*Y,'wide T3')
    require(K**15>(2*g)**5*Y*Q(367,10)**3,'half T3')
    # T4. One of three alternatives for the cube base.
    require((h/hi)**5*K**20>Y*(6*10**9)**8,'squarefree proper support')
    require((h/lo)**5*10**128<Y,'full support')
    require((hi/h)**5*Y*10**192<L**20,'exceptional 823')
    for t,gap in [(Q(596,100),773*10**46),(Q(367,10),978*10**47)]:
        for m,n,_ in LIFTS:
            left,right=Q(m,n)*Q(1,10**16),Q(m,n)*t
            require(left<1<right and m*m*n**3==D,'lifts')
            for z in (left,right):
                require(abs(z-1)**5*D*Y>z**2*gap**5,'base gap')


def allow(s,k):
    es=tuple(map(int,s))
    pts=list(old.vertices(es,old.floors(es,k)))
    require(pts,s)
    for j in (3,4):
        checks=list(bounds(s,j,k))
        for lo,hi in (WIDE,HALF):
            direct=not any(p>q*hi**e if lower else p<q*lo**e for lower,p,q,e in checks)
            left=right=False
            for p,q,e in pts:
                x=(1000*C**j)**e*p**j
                y=(D*Y)**e*q**j
                left|=x<=hi**e*y
                right|=x>=lo**e*y
                if left and right:
                    break
            require(direct==(left and right),('comparisons',s,j,k,lo))
            yield direct


def report():
    inequalities()
    rows=list(DictReader(prev.ORDERS.read_text().splitlines()))
    require(len(rows)==81 and sum(r['original_50']=='1' for r in rows)==50,'scope')
    live=set(old.enumerate_orders())
    require(live=={s for r in rows for s in r['remaining_orders'].split()},'previous table')
    canonical=set()
    small=set()
    groups=[[set() for i in range(4)] for k in (prev.K,K)]
    yield 'exponents,original_50,remaining_orders,weight15,T3_wide,T3_half,T4_wide,T4_half'
    for row in rows:
        names=set(row['remaining_orders'].split())
        label=row['exponents']
        for s in names:
            es=tuple(map(int,s))
            require(''.join(sorted(s))==label and prod(t**e for t,e in zip(old.floors(es,K),es))<Y,'global')
            clean=all(e%2==0 or e%3==0 for e in es)
            require(clean==(row['original_50']=='1'),'canonical')
            if clean:
                canonical.add(s)
            if sum(es)==15:
                small.add(s)
                require(sum(e%2 for e in es)==3 and max(es)<=7,'weight 15')
                for b in allocations(es):
                    require(sum(b)==3 and max(b)==1 and sum(e-3*i for i,e in zip(b,es))==6,'bases')
            for k,slots in zip((prev.K,K),groups):
                for slot,ok in zip(slots,allow(s,k)):
                    if ok:
                        slot.add(s)
        yield ','.join([label,row['original_50'],row['remaining_orders'],str(int(bool(names&small)))]+
                       [' '.join(sorted(names&g)) for g in groups[1]])
    labels=lambda ss:{''.join(sorted(s)) for s in ss}
    require((len(labels(live)),len(live),len(labels(canonical)),len(canonical))==(60,420,30,199),'totals')
    require(labels(small)==WEIGHT15 and len(small)==112 and len(small&canonical)==40,'small branch')
    require(labels(small&canonical)=={'222333','23334'},'canonical small')
    for t,z,n in zip(*groups,[(45,23,14,9),(42,23,13,9),(11,11,1,1),(11,11,1,1)]):
        require(z<=t and (len(t),len(z),len(t&canonical),len(z&canonical))==n,'comparisons')
    p,q,u,v=groups[1]
    require(p==q and u==v and not (p&u or small&(p|u)),'same sets')
    require(labels(p&canonical)=={'234','2334'} and u&canonical=={'823'},'canonical bands')
    require(labels(p-canonical)=={'25','225','2225','235','2235'},'shared prime')
    require(u==set('35 72 227 237 273 327 372 345 354 435 823'.split()),'T4 orders')
    for s in p:
        prev.check_support(s,3)
    for s in u:
        prev.check_support(s,4)


if __name__=='__main__':
    records(argv[1:])
    old.previous.verify([])
    require(old.OUTPUT.read_text().splitlines()==list(old.report()),'72H table')
    require(prev.ORDERS.read_text().splitlines()==list(prev.report()),'108H table')
    peak()
    require(ORDERS.read_text().splitlines()==list(report()),'144H table')
    print('Raw products compared.' if argv[1:] else 'Archive checks only. Replay the C++ products separately.')
    print('144H. Largest-prime gap checked. Global counts unchanged. 23 and 11 orders in the two bands.')
