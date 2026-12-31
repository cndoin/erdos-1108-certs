"""Negative tests for the new cubic scan and a direct check of the exponent-two classes."""
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

import min14_fourcube143 as m
from min14_order1400_tests import rejected


def classes():
    for p in range(7,998):
        if p!=9 and (p%3!=1 or any(p%k==0 for k in range(2,isqrt(p)+1))):
            continue
        cubes={pow(i,3,p) for i in range(p) if gcd(i,p)==1}
        direct={i for i in range(1,p) if gcd(i,p)==1 and m.Y*pow(i,-2,p)%p in cubes}
        crt={m.Y**2*u%p for u in cubes}
        char={i for i in range(p) if pow(i*i,(p-1)//3,p)==pow(m.Y,(p-1)//3,p)}
        m.require(direct==crt==char and len(crt)==(p-1)//3,('local',p))


def damaged(folder):
    lines=m.ARCHIVE.read_bytes().splitlines(keepends=True)
    path=folder/'bad.csv'
    for bad in (lines[:2]+lines[3:],lines+lines[1:2],
                lines[:-1]+[lines[-1].rstrip()],lines[:-1]+[lines[-1][:-2]+b'1\n']):
        path.write_bytes(b''.join(bad))
        rejected(lambda:m.coverage([path],True))
    # A valid shorter prefix and the older exponent-one sweep cannot replace these rows.
    path.write_bytes(b''.join(lines[:-1]))
    rejected(lambda:m.verify([path],True))
    rejected(lambda:m.verify([m.ROOT/'min14_cubetail143_prefix.csv'],True))
    path.write_bytes(b''.join(lines[:-1]))
    rejected(lambda:m.verify([path],False))


def allocations():
    from collections import Counter
    from csv import DictReader
    from itertools import product
    before=list(DictReader(m.m.ORDERS.read_text().splitlines()))
    after=list(DictReader(m.ORDERS.read_text().splitlines()))
    totals=Counter()
    require=m.require
    twice=set()
    for a,b in zip(before,after,strict=True):
        code=a['exponents']
        require(code==b['exponents'] and a['original_50']==b['original_50'],'labels')
        if not a['remaining_orders']:
            require(a['decision']==b['decision'] and not b['remaining_orders'],'prior closure')
            continue
        es=list(map(int,code))
        options=[[(i,j) for i in range(1+e//2) for j in range(1+e//3)
                  if 2*i+3*j==e] for e in es]
        splits=list(product(*options))
        require(len(splits) in (1,2),'representation count')
        counts=[sum(j for i,j in ab) for ab in splits]
        dropped=max(counts)>=4
        require(dropped==(b['decision']=='four_cube_factors'),'independent exclusion')
        require(b['remaining_orders']==('' if dropped else a['remaining_orders']),'orders')
        if dropped:
            continue
        if len(splits)==2:
            require(sorted(counts)==[1,3],'two assignments')
            twice.add(code)
        for ab in splits:
            x,y=zip(*ab)
            totals[sum(y)]+=1
            require(max(y)<=2 and sum(y)<=3,'cube base')
            if sum(es)%2==0:
                require(sum(y)==2 and max(y)==1 and len(splits)==1,'even weight')
            if sum(y)==3:
                require(sum(x)<=2 and max(x)==1,'square base')
            if max(y)==2:
                require(sum(y)==3 and len(splits)==2,'repeated prime')
    m.require(twice=={'236','238','256','2236'} and totals=={1:24,2:20,3:9},'assignment counts')


if __name__=='__main__':
    classes()
    m.verify([],False)
    allocations()
    with TemporaryDirectory() as folder:
        damaged(Path(folder))
    print('All local images matched. Invalid and mismatched rows rejected.')
