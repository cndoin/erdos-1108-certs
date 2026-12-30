"""Fixed d=143. Check the extension of the 72H records and the base ratio gap."""
from csv import DictReader
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from sys import argv

import min14_wheel143 as w
import min14_wheel143_orders as old
from min14_cube127 import allocations
from min14_six143_orders import bounds
from min14_sum143 import LIFTS, lift
from min14_wheel143 import H, ROOT, Y, require
from min14_wheel143_orders import A, B, C, D, L

K=108*H
EXTRA=((6,1,12,18),(6,5,12,18))
JOBS=w.JOBS+EXTRA
PROG=ROOT/'min14_ratio143.csv'
FACTS=ROOT/'min14_ratio143_factorials.csv'
UNITS=ROOT/'min14_ratio143_units.csv'
ORDERS=ROOT/'min14_ratio143_orders.csv'
SEAL='fe5fb1f2ee489c63756a2e8fbb495ab29ecf2158c38098a504ced76a2531c554'
RECOVERY='829c93b60f4eb449f5bbc0bb649cd8683ae043b8ba4b1b860dfebc370bc33077'
BANDS=((3,500,2000),(4,500,2000),(4,95,850000))


def prefix(data,n):
    return b''.join(data.splitlines(keepends=True)[:n+1])


def records(paths=()):
    require(len(paths) in (0,3),'optional long output, 30H folder and progression folder')
    require(w.check(paths)==72*H,'old factorials')
    raw=PROG.read_bytes()
    require(raw.startswith(w.PROG.read_bytes()),'72H streams')
    require(sha256(raw).hexdigest()==SEAL,'stream hash')
    recovered=(w.HEAD+'\n').encode()+raw[len(w.PROG.read_bytes()):]
    require(sha256(prefix(recovered,5)).hexdigest()==RECOVERY,'interrupted prefix')
    if paths:
        require(w.replay(Path(paths[-1]),JOBS)==raw,'raw inputs')
    facts,units=w.reconstruct(raw,JOBS)
    require(facts.startswith(w.FACTS.read_bytes()) and units.startswith(w.UNITS.read_bytes()),'72H prefix')
    require(facts==FACTS.read_bytes() and units==UNITS.read_bytes(),'stored results')
    expected=w.SMALL+tuple(j*H for j in w.FACTORIAL_KEYS)+(K,)
    require(w.verify_rows(FACTS,expected)==K,'108H factorial')
    added=w.numbers(units,w.old.UHEAD)[-11:]
    require([k for k,_,_ in added]==[72*H+6*t for t in w.keys(12,18,False)],'unit endpoints')
    return K


def ratio_checks():
    lift()
    g=Q(C**3,D)
    h=Q(C**4,D)
    require(K==1899956092796928 and g==Q(65,2304) and h==Q(A,B),'scales')
    require(2*C**2<D and K**15<Y<K**16,'second and weight')
    require(C**35*K**30>(2677107*D)**7*Y**2 and C**5*8000000>2677107*D,'fifth')
    # T3. For u=xy/rad(Y), x lies between 17u^3 and 71u^3.
    require(17*g<Q(1,2) and 71*g>2 and Y%8==3 and Y%31 not in {t**3%31 for t in range(31)},'nonpowers')
    require(K>71 and Y<17**2*K**12*L**3,'u is prime and u^2 cannot divide y')
    require(71**6*Y<17**2*K**12*L**3,'canonical a < K^2')
    require(K**15>(2*g)**5*Y*Q(871,100)**3,'T3 ratio')
    # T4. Squarefree y gives integral rad(Y)/y.
    require((h/2)**5*K**20>Y*57975132811**8,'proper support')
    require((2*h)**5*10**216<Y,'full support')
    require((2/h)**5*Y*(9*10**16)**12<L**20,'second allocation of 823')
    # Direct comparison for the wider canonical interval.
    require((Q(95,1000)/h)**3*K**16>Y and (850/h)**2*Y<L**11,'823')
    require(10**7*h*Y<8*K**16,'239')
    # Both assignments of the primes in D.
    z=Q(1838,1000)
    for a,b,_ in LIFTS:
        require(Q(a,b)*Q(871,100)>z and Q(a,b)/(9*10**16)<Q(1,10**16),'lift ratios')
    for r in (z,Q(1,10**16)):
        require(abs(r-1)**5*D*Y>r**2*(216*10**47)**5,'absolute gap')


def band(wd,k):
    # Direct suffix bounds and independently the vertices of the
    # log-coordinate relaxation using all the updated floors.
    es=tuple(map(int,wd))
    pts=list(old.vertices(es,old.floors(es,k)))
    require(pts,wd)
    for j,lo,hi in BANDS:
        direct=not any(p>q*hi**e if lower else p<q*lo**e
                       for lower,p,q,e in bounds(wd,j,k))
        low=high=False
        for p,q,e in pts:
            a=(1000*C**j)**e*p**j
            b=(D*Y)**e*q**j
            low|=a<=hi**e*b
            high|=a>=lo**e*b
        require(direct==(low and high),(wd,j,k,'two comparisons'))
        yield direct


def check_support(name,j):
    es=tuple(map(int,name))
    for b in allocations(es):
        a=tuple((e-3*t)//2 for e,t in zip(es,b))
        require(all(i>=0 and 2*i+3*t==e for e,i,t in zip(es,a,b)),name)
        if j==3:
            require(sum(i+t-1 for i,t in zip(a,b))==1 and max(b)==1,'one repetition')
        elif max(b)>1:
            require((name,a,b)==('823',(1,1,0),(2,0,1)),'exception')
        elif min(b)==1:
            require(name=='35','full support')


def report():
    ratio_checks()
    rows=list(DictReader(old.OUTPUT.read_text().splitlines()))
    require(len(rows)==81 and sum(r['original_50']=='1' for r in rows)==50,'original cases')
    live=set(old.enumerate_orders())
    # Increasing the lower bound cannot restore a word that already failed.
    fresh={s for s in live if prod(h**e for h,e in zip(old.floors(tuple(map(int,s)),K),map(int,s)))<Y}
    require(fresh==live=={s for r in rows for s in r['remaining_orders'].split()},'global scope')
    canonical={s for s in live if all(int(e)%2==0 or int(e)%3==0 for e in s)}
    labels=lambda ss:{''.join(sorted(s)) for s in ss}
    require((len(labels(live)),len(live),len(labels(canonical)),len(canonical))==(60,420,30,199),'counts')
    before=[set() for _ in BANDS]
    after=[set() for _ in BANDS]
    yield 'exponents,original_50,remaining_orders,T3_half,T4_half,T4_wide'
    for r in rows:
        names=set(r['remaining_orders'].split())
        for s in names:
            require((s in canonical)==(r['original_50']=='1'),'family')
            for k,groups in ((72*H,before),(K,after)):
                for accept,group in zip(band(s,k),groups):
                    if accept:
                        group.add(s)
        yield ','.join([r['exponents'],r['original_50'],r['remaining_orders']]+
                       [' '.join(sorted(names&t)) for t in after])
    for i,(a,b,delta,counts) in enumerate(zip(before,after,['35223 53223','283 553','283 553'],
                                              [(44,42,13,13),(13,11,2,1),(19,17,2,1)])):
        require(b<a and a-b==set(delta.split()),('change',i))
        require((len(a),len(b),len(a&canonical),len(b&canonical))==counts,'band totals')
    require(labels(after[0]&canonical)=={'234','2334','23334'},'T3 canonical')
    require(after[1]==set('35 72 227 237 273 327 372 345 354 435 823'.split()),'T4')
    require(after[1]&canonical==after[2]&canonical=={'823'},'T4 canonical')
    for j,names in enumerate(after[:2],3):
        for name in names:
            check_support(name,j)


if __name__=='__main__':
    records(argv[1:])
    old.previous.verify([])
    require(old.OUTPUT.read_text().splitlines()==list(old.report()),'prior table')
    require(ORDERS.read_text().splitlines()==list(report()),'new table')
    print('Raw progression runs matched.' if argv[1:] else 'Archive only. Replay the C++ computations separately.')
    print('108H checked. 60 lists, 420 orders, including 30 canonical lists and 199 canonical orders.')
