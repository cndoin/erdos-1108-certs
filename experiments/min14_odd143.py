"""Fifth powers in Y = a^3 b^5 at d=143. Check both sweeps and rebuild the prime orders."""
from csv import DictReader
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path
from sys import argv

import min14_fourcube143 as prev
from min14_fourcube143 import K, ROOT, U, Y, require
from min14_live143 import EXTRA, power_rows
from min14_order1400 import rows
from min14_order1400_tests import words

A=24*U
BATCH=ROOT/'min14_odd143_batch.csv'
SCALAR=ROOT/'min14_odd143_scalar.csv'
ORDERS=ROOT/'min14_odd143_orders.csv'
SEALS=('bd9e5acb06c00d1859f7bc099573d70a4610642e60667fbe6a2606f137b258ae','a606bbc8bd9ff3a575cd2f0ce90f6b0e54ab7447ffbd21f8c8868ae3f96a9f04')
HEAD='swap,wrap,left_classes,right_classes,pairs,after_five,through599,first_survivor,divisors'
LEFT=(2,25,41,151,191,211,241)
RIGHT=(11,31,61,71,3,101,131,181)


def local():
    # Enumerate a^3*w^5 = Y directly in the unit group, including modulo 25.
    out={}
    for p in range(2,600):
        if p!=25 and any(p%k==0 for k in range(2,isqrt(p)+1)):
            continue
        units=[i for i in range(1,p) if gcd(i,p)==1]
        values={Y*pow(i,-5,p)%p for i in units}
        out[p]={x for x in units if pow(x,3,p) in values}
        require(gcd(Y,p)==1 and out[p]=={Y**2*pow(i,5,p)%p for i in units},p)
    require(prod(LEFT)*prod(RIGHT)>A and gcd(prod(LEFT),prod(RIGHT))==1,'period')
    return out


def outputs(batch,scalar):
    images=local()
    sizes=tuple(prod(len(images[p]) for p in side) for side in (LEFT,RIGHT))
    require(sizes==(73543680,75479040),'CRT counts')
    runs=rows(batch,HEAD)
    head,stats,*values=Path(scalar).read_text().splitlines()
    require(head=='pairs,after_five,through599' and len(runs)==4,'run headers')
    totals=tuple(map(int,stats.split(',')))
    require(not values and totals==(4176162698,1312797,0),'scalar counts')
    for i,row in enumerate(runs):
        swap,wrap,n,m,pairs,passed,count,example,divisors=row
        require((swap,wrap)==divmod(i,2) and (n,m)==(sizes[::-1] if swap else sizes),'split')
        require(pairs>passed>=count>=0 and passed==(1312797 if wrap else 0) and not divisors,'counts')
        require(row[4:7]==runs[wrap][4:7],'swapped counts')
        require(count==example==0 and pairs==(1810 if not wrap else 4176160888),'wrapped pairs')
    require(totals==tuple(sum(r[k] for r in runs[:2]) for k in (4,5,6)),'independent totals')
    return totals


def inequalities():
    require(959920164403200*Y==sum(map(factorial,(14,17,24,143))) and K==192*2**44,'input')
    power_rows(ROOT/'min14_extra143.csv',EXTRA)
    require(EXTRA[5,3]==U and U**13>Y,'old bound')
    cap=23446425779168071605
    require(23*U<cap<A and K**5*cap**8<Y<K**5*(cap+1)**8,'535 crossing')
    q=23120429137760269165
    require(A**3*(K*q)**5<Y<A**3*(K*(q+1))**5 and A*1000>1038*q,'larger fifth prime')
    a=59224671853392711350134206
    require(a**3*K**10<Y<(a+1)**3*K**10 and K**2>192636*a,'cube base cap')


def fresh(cut):
    rules={**prev.m.old.RULE,(3,2):prev.END,(5,3):cut}
    for es in words(14):
        floor=K
        room=Y-1
        for i,e in enumerate(es):
            for (d,r),h in rules.items():
                if e%d==r and all(f%d==0 for j,f in enumerate(es) if j!=i):
                    floor=max(floor,h)
            room//=floor**e
        if room:
            require(max(es)<=8,'encoding')
            yield ''.join(map(str,es))


def report():
    old=prev.ORDERS.read_text().splitlines()
    require(list(prev.report())==old,'previous orders')
    data=list(DictReader(old))
    before={w for row in data for w in row['remaining_orders'].split()}
    after=set(fresh(A))
    require(set(fresh(U))==before-{'355'} and after==before-{'355','535'},'changes')
    require(len(after)==299 and len({''.join(sorted(w)) for w in after})==49,'orders')
    require({w for w in after if all(int(e)%2 for e in w)}=={'35','53','335','353','553'},'odd')
    yield old[0]
    for row in data:
        names=set(row['remaining_orders'].split())
        kept=names&after
        require(bool(kept)==bool(names),'lists')
        if names-kept:
            require(row['original_50']=='0' and row['exponents']=='355' and kept=={'553'},'affected list')
        row['removed_here']=' '.join(sorted(names-kept))
        row['remaining_orders']=' '.join(sorted(kept))
        yield ','.join(row.values())


def check(paths=()):
    require(len(paths) in (0,2),'supply both raw sweeps')
    for p,d in zip((BATCH,SCALAR),SEALS):
        require(sha256(p.read_bytes()).hexdigest()==d,p)
    totals=outputs(BATCH,SCALAR)
    if paths:
        require(outputs(*paths)==totals,'raw survivors')
        for p,q in zip(paths,(BATCH,SCALAR)):
            require(Path(p).read_bytes()==q.read_bytes(),'raw comparison')
    inequalities()
    require(ORDERS.read_text().splitlines()==list(report()),'order table')
    print('Fifth-power totals',totals,'orders removed: 355 and 535. d=143 OPEN.')


if __name__=='__main__':
    check(argv[1:])
    print('Raw sweeps matched.' if argv[1:] else 'Archives only. Replay the two C++ sweeps separately.')
