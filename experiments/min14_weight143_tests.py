"""Check the two new progression streams and the change in the original lists."""
from collections import Counter
from csv import DictReader
from itertools import product
from math import factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory

import min14_weight143 as m
from min14_order1400_tests import rejected


def independent():
    Y,rem=divmod(sum(factorial(n) for n in [143,24,17,14]),959920164403200)
    H=1<<44
    m.require(rem==0 and Y==m.Y,'fixed sum')
    # Divide successive prefixes, reverse the two streams and check each cut.
    def read(path):
        return [list(map(int,line.split(','))) for line in path.read_text().splitlines()[1:]]
    front=read(m.peak.UNITS)[-1]
    m.require(front[0]==144*H and front[1]*front[2]%Y==1,'seed')
    z=front[1]
    pieces={}
    for stride,s,a,n,v,u in read(m.PROG):
        m.require((stride,a)==(6,24) and s in (1,5) and (s,n) not in pieces,'progression')
        m.require(0<v<Y and 0<u<Y and v*u%Y==1,'inverse')
        pieces[s,n]=v,u
    cuts=[1<<i for i in (16,24,32,40,42)]+[i*H for i in range(1,9)]
    m.require(len(pieces)==2*len(cuts),'paired inputs')
    for s in (1,5):
        direct=1
        for j in reversed(range(65536)):
            direct=direct*(144*H+6*j+s)%Y
        m.require(direct==pieces[s,cuts[0]][0],'direct')
    prior={5:1,1:1}
    for n,(k,v,u) in zip(cuts,read(m.UNITS)[-13:],strict=True):
        for s in (5,1):
            p,q=pieces.pop((s,n))
            z=z*prior[s]*p%Y
            prior[s]=q
        m.require(k==144*H+6*n and v==z and z*u%Y==1,'unit')
    m.require(not pieces and k==m.K,'complete')


def orders(before,after):
    # Apply just the two inequalities to the previously published words.
    gone=set()
    counts=Counter()
    fourth=set()
    four_factors=set()
    for x,y in zip(before,after,strict=True):
        code=x['exponents']
        m.require((code,x['original_50'])==(y['exponents'],y['original_50']),'labels')
        keep,drop=set(),set()
        for s in x['remaining_orders'].split():
            es=list(map(int,s))
            t=prod((182126*10**18 if e%3==1 and all(f%3==0 for f in es[:i]+es[i+1:])
                    else 186*m.H)**e for i,e in enumerate(es))
            (keep if t<m.Y else drop).add(s)
        m.require(keep==set(y['remaining_orders'].split()) and drop==set(y['removed_here'].split()),code)
        m.require(bool(keep)==(y['decision']=='open'),code)
        if x['original_50']=='1' and drop:
            gone.add(code)
        if not keep:
            continue
        for r,s in ((2,3),(3,4)):
            options=[[(i,j) for i in range(e//r+1) for j in range(e//s+1) if r*i+s*j==e]
                     for e in map(int,code)]
            for ab in product(*options):
                counts[r,s]+=1
                a,b=map(sum,zip(*ab))
                if r==3:
                    fourth.add(code)
                    m.require(max(a,b)<=2 and all(max(t)<=1 for t in ab),code)
                elif b>=3:
                    m.require(a<=2 and all(i<=1 for i,j in ab),code)
                    if b==4:
                        four_factors.update(keep)
                        m.require(a==1 and all(i*j==0 for i,j in ab),code)
                        m.require(x['original_50']=='1' and all(word.endswith('2') for word in keep),code)
    m.require(four_factors=={'33332','3362','3632','6332','392','932'},four_factors)
    m.require(gone=={'222333','23334','3334'},'original family')
    m.require(fourth=={'34','334','344','3344','347'},'fourth powers')
    m.require(counts=={(2,3):58,(3,4):5},counts)


def corrupt():
    rows=m.PROG.read_bytes().splitlines(keepends=True)
    for bad in [rows[:-1],rows[:7]+rows[8:],rows+[rows[-1]],rows[:3]+rows[2:]]:
        rejected(lambda:m.reconstruct(b''.join(bad)))
    for j in range(6):
        r=rows[-1].decode().strip().split(',')
        r[j]=str(int(r[j])+1)
        rejected(lambda:m.reconstruct(b''.join(rows[:-1])+(','.join(r)+'\n').encode()))
    with TemporaryDirectory() as tmp:
        for name in ('PROG','UNITS'):
            src=getattr(m,name)
            path=Path(tmp)/src.name
            lines=src.read_bytes().splitlines(keepends=True)
            lines[-1]=lines[-1].rsplit(b',',2)[0]+b',1,1\n'
            path.write_bytes(b''.join(lines))
            m.require(src.read_bytes()!=path.read_bytes(),'mutation')
            try:
                setattr(m,name,path)
                rejected(m.records)
            finally:
                setattr(m,name,src)


if __name__=='__main__':
    m.records()
    independent()
    orders(DictReader(m.ORIGINAL.read_text().splitlines()),DictReader(m.ORDERS.read_text().splitlines()))
    corrupt()
    print('Paired outputs checked independently. Damaged streams rejected. Three canonical lists removed.')
