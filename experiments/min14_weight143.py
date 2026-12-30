"""At d=143 verify the new wheel products and classify all remaining orders."""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

import min14_peak143 as peak
from min14_peak143 import C, D, H, ROOT, Y, old, require, w
from min14_cubetail143_final import ORDERS as ORIGINAL
from min14_order1400_tests import words
from min14_twobase143 import two_bases

K=192*H
JOBS=((6,1,24,32),(6,5,24,32))
PROG=ROOT/'min14_weight143.csv'
UNITS=ROOT/'min14_weight143_units.csv'
ORDERS=ROOT/'min14_weight143_orders.csv'
SEAL='e2b674d6547557a6aa267a25eb892b79dafaab969e59ee4c8b4584b56ad99a5a'
LIMIT=old.LIMIT
REMOVED={'222333','22335','23334','2337','2355','3345','357','3334'}


def combined(raw):
    require(raw.startswith((w.HEAD+'\n').encode()),'new header')
    return peak.PROG.read_bytes()+raw.split(b'\n',1)[1]


def reconstruct(raw):
    facts,units=w.reconstruct(combined(raw),peak.JOBS+JOBS)
    require(facts==peak.FACTS.read_bytes() and units.startswith(peak.UNITS.read_bytes()),'144H prefixes')
    added=w.numbers(units,w.old.UHEAD)[-13:]
    require([k for k,_,_ in added]==[peak.K+6*t for t in w.keys(24,32,False)],'new indices')
    return units


def records(paths=()):
    require(len(paths) in (0,3),'optional long output, 30H folder and progression folder')
    require(peak.records(paths)==144*H,'144H')
    data=PROG.read_bytes()
    require(sha256(data).hexdigest()==SEAL,'progression digest')
    # The interrupted second stream had its header and six complete rows.
    lines=data.splitlines(keepends=True)
    recovered=lines[0]+b''.join(lines[14:20])
    require(sha256(recovered).hexdigest()=='e530fe361c7740d2d56e9ba8f67c3684832dab83e2bd4023d44ae6e0edc3266a','recovery')
    if paths:
        require(w.replay(Path(paths[-1]),JOBS)==data,'raw streams')
    units=reconstruct(data)
    require(UNITS.read_bytes()==units,'unit products')
    rows=w.numbers(units,w.old.UHEAD)
    require(rows[-1][0]==K and rows[-2][0]==186*H,'endpoints')
    require([k for k,z,u in rows if k**15>Y]==[186*H,K],'weight crossing')
    require([k for k,z,u in rows if k**9*LIMIT**4>Y]==[186*H,K],'3334 crossing')
    return K


def fresh(k):
    # Start directly from weight <= 14. Rebuild single-prime floors by
    # divisibility of every other exponent, then propagate in prime order.
    require(k**14<Y<k**15 and LIMIT==182126*10**18,'budget')
    result=set()
    for es in words(14):
        bound=k
        room=Y-1
        for i,e in enumerate(es):
            for (m,r),h in old.RULE.items():
                if e%m==r and all(t%m==0 for j,t in enumerate(es) if i!=j):
                    bound=max(bound,h)
            room//=bound**e
        if room:
            require(max(es)<=9,'decimal code')
            result.add(''.join(map(str,es)))
    return result


def report():
    require(sum(map(factorial,[14,17,24,143]))==D*Y and K==3377699720527872,'fixed input')
    require(180*H<K and (180*H)**15<Y and (180*H)**9*LIMIT**4<Y,'previous unit')
    require(41167198360928285**14<Y<41167198360928286**14,'largest prime')
    require(old.RULE[3,1]==LIMIT and old.RULE[3,2]==6500*10**18 and
            old.RULE[8,3]==841000*10**18,'base floors')
    require(min(K**6,old.RULE[8,3]**3)*old.RULE[3,2]**8>Y,'square fourth-power base')
    # Four factors in the cube base force a single large prime in the square base.
    z=old.RULE[3,2]
    cap=134937592297110235738705
    small=25513347127716551
    require(cap**2*K**12<Y<(cap+1)**2*K**12,'square base cap')
    require(small**3*z**2*K**9<Y<(small+1)**3*z**2*K**9,'other prime cap')
    require(z>254768*small,'separation')
    live=fresh(K)
    require(live==fresh(186*H),'first crossing')
    rows=list(DictReader(ORIGINAL.read_text().splitlines()))
    require(len(rows)==81 and sum(r['original_50']=='1' for r in rows)==50,'scope')
    before={s for r in rows for s in r['remaining_orders'].split()}
    require(len(before)==420 and live<before,'previous orders')
    require(before-live=={s for s in before if sum(map(int,s))==15 or s=='3334'},'exact change')
    canonical=set()
    counts=Counter()
    families=set()
    gone=set()
    labels=lambda ss:{''.join(sorted(s)) for s in ss}
    yield 'exponents,original_50,decision,removed_here,remaining_orders,power_pairs'
    for row in rows:
        code=row['exponents']
        names=set(row['remaining_orders'].split())
        kept=names&live
        reason=row['decision']
        require(not names or labels(names)=={code},'label')
        require(not kept or kept==names,'whole lists')
        if names and not kept:
            gone.add(code)
            reason='cube_and_prime' if code=='3334' else 'weight15'
        pairs=[]
        if kept:
            es=tuple(map(int,code))
            require(gcd(*es)==1 and sum(es)<=14,'exponents')
            families.add(tuple(sorted({next(k for k in range(2,e+1) if e%k==0) for e in es})))
            if row['original_50']=='1':
                canonical.update(kept)
            for m in range(2,8):
                for n in range(m+1,15-m):
                    if two_bases(es,m,n):
                        pairs.append(f'{m}+{n}')
                        counts[m,n]+=1
        yield ','.join([code,row['original_50'],reason,' '.join(sorted(names-kept)),
                        ' '.join(sorted(kept)),' '.join(pairs)])
    require({t for t in labels(live) if all(int(e)%2 for e in t)}=={'35','335','355'},'odd lists')
    require(gone==REMOVED and len(families)==7,'lists and families')
    require(counts=={(2,3):52,(2,5):13,(2,7):2,(3,4):5,(3,5):3,(4,5):1},'power pairs')
    require(canonical=={s for s in live if all(int(e)%2==0 or int(e)%3==0 for e in s)},'canonical')
    require((len(labels(live)),len(live),len(labels(canonical)),len(canonical))==(52,307,27,158),'counts')
    for name in live:
        es=tuple(map(int,name))
        m=max(es)
        h=old.floors(es,K)
        require(prod(t**e for t,e in zip(h,es))<Y,'floor confirmation')
        r=Y*prod(t**(m-e) for t,e in zip(h,es))
        require(r**5>(8447037*Y)**m,('radical',name))
    require(C**5*8447037>214904714401330*D,'full sum')


def check(paths=()):
    records(paths)
    old.previous.verify([])
    require(peak.ORDERS.read_text().splitlines()==list(peak.report()),'144H orders')
    require(ORDERS.read_text().splitlines()==list(report()),'weight orders')


if __name__=='__main__':
    check(argv[1:])
    print('Raw progressions matched.' if argv[1:] else 'Archive only. Replay the C++ products separately.')
    print('192H unit products. 52 lists / 307 orders. Canonical 27 of 50 / 158 orders. d=143 OPEN.')
