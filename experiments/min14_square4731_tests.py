"""Check square-class controls and deliberately damage the d=143 extension."""
from pathlib import Path
from sys import argv
from tempfile import TemporaryDirectory

import min14_square4731 as m
from min14_order1400_tests import rejected
from min14_square4731 import require


def tests(paths):
    data=m.archive()
    bins=m.rows(m.BINS,m.IHEAD)
    require(len(paths) in (0,4),'supply the first four blocks in both widths')
    if paths:
        a,b=m.control(paths[:2],paths[2:])
        require(a==data[:4],'first blocks')
        if len(data)==4:
            require(b==bins,'control bins')
    for bad in (data[1:],data+data[-1:],data[:-1],[data[0][:-1]+(1,)]+data[1:]):
        rejected(lambda:m.validate(bad,bins))
    for bad in (bins[1:],bins[::-1],bins+bins[-1:],[(1401,0)]+bins[1:]):
        rejected(lambda:m.validate(data,bad))
    rejected(lambda:m.validate(m.rows(m.old.BLOCKS,m.BHEAD),bins))
    rejected(lambda:m.parts([m.BLOCKS,m.BINS]))
    with TemporaryDirectory() as tmp:
        raw=Path(tmp)/'raw'
        blocks=Path(tmp)/'blocks'
        full=[(i,0) for i in range(1,m.START+1)]+bins
        raw.write_bytes(m.text(m.IHEAD,full).encode('ascii'))
        require(m.archive([m.BLOCKS,raw])==data,'expanded bins')
        blocks.write_bytes(m.BLOCKS.read_bytes().rstrip())
        rejected(lambda:m.parts([blocks,raw]))
        full[0]=(1,1)
        full[-1]=(m.END,full[-1][1]-1)
        raw.write_bytes(m.text(m.IHEAD,full).encode('ascii'))
        rejected(lambda:m.parts([m.BLOCKS,raw]))


def deductions():
    from csv import DictReader
    from itertools import product
    import min14_suffix143 as s
    # Recompute the canonical orders using only single suffix comparisons.
    canon=set()
    for w in s.generate(14):
        reject=False
        for d,r,h in ((2,1,m.CUT),(3,2,135000*m.U),(3,1,182126*m.U)):
            exceptional=[i for i,e in enumerate(w) if e%d]
            if len(exceptional)==1:
                i=exceptional[0]
                if w[i]%d==r and m.K**sum(w[:i])*h**sum(w[i:])>=m.Y:
                    reject=True
        if not reject:
            canon.add(''.join(map(str,w)))
    data=list(DictReader(m.ORDERS.read_text().splitlines()))
    require(canon=={w for row in data if row['original_50']=='1'
                    for w in row['remaining_orders'].split()} and len(canon)==144,'suffix orders')
    # Solve each 2i+3j=e directly, allowing shared primes.
    twice={}
    for row in data:
        if row['decision']!='open':
            continue
        es=tuple(map(int,row['exponents']))
        choices=[[(i,j) for i in range(e//2+1) for j in range(e//3+1)
                  if 2*i+3*j==e] for e in es]
        splits=list(product(*choices))
        require(len(splits) in (1,2),'multiplicity')
        if len(splits)==2:
            require(row['original_50']=='1','both pairs require the coprime family')
            twice[row['exponents']]=sum(all(i*j==0 for i,j in split) for split in splits)
        for w in row['remaining_orders'].split():
            if sum(es)>=13 and sum(e%2 for e in es)==1:
                require(w[-1]=='3' and sum(es)==13,'largest odd prime')
    require(twice=={'236':2,'238':1,'2236':2},'coprime assignments')


if __name__=='__main__':
    m.check()
    deductions()
    tests(argv[1:])
    print('Widths matched.' if argv[1:] else 'Archive only. Supply both width controls separately.')
    print('Reordered, truncated, overlapping and damaged rows rejected.')
