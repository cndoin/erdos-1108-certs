"""Independent cutoff checks and malformed-data controls at d=143."""
from csv import DictReader
from io import StringIO
from itertools import combinations
from math import gcd
from pathlib import Path
from sys import argv
from tempfile import TemporaryDirectory

import min14_centers143 as c
from min14_factorial143 import SMALL, verify_rows

require=c.require


def gaps():
    # Rearrange each endpoint inequality separately for the spread.
    available=set()
    for n in range(11,16):
        z=c.iroot(c.Y,n)
        low=z-3*c.L
        high=z+3*c.L+1
        limits=[]
        for i in range(1,n):
            # Ceiling in the first expression and floor in the second.
            top=c.iroot((c.Y-1)//low**i,n-i)+1
            bottom=c.iroot(c.Y//high**(n-i),i)
            limit=max(top-low,high-bottom)
            limits.append(limit)
            if limit<=c.D:
                available.add((i,n-i))
        require(min(limits)==c.LOW[n],('independent cutoff',n))
    require(available=={(6,6),(7,7)},'cuts')
    data=DictReader(StringIO(c.ORDERS.read_text()))
    got={s for row in data for s in row['orders_with_spread_at_most_110000000000'].split()}
    expected=set()
    # Divide a row of n positions into consecutive parts of size at least 2.
    for left,right in available:
        n=left+right
        for k in range(1,n//2):
            for divs in combinations(range(2,n-1),k):
                if left not in divs:
                    continue
                cuts=(0,)+divs+(n,)
                steps=[v-u for u,v in zip(cuts,cuts[1:])]
                if min(steps)<2 or gcd(*steps)!=1:
                    continue
                key=''.join(str(d)+('|' if i==left else '') for d,i in zip(steps,divs+(n,)))
                expected.add(key)
    require(got==expected and len(got)==69,'word enumeration')


def reject(test):
    try:
        test()
    except ValueError:
        return
    raise ValueError('corruption accepted')


def negative():
    with TemporaryDirectory() as work:
        scratch=Path(work)/'changed.csv'
        for edge,path in [(True,c.EDGES),(False,c.CORE)]:
            rows=path.read_text().splitlines()
            last=4 if edge else 5
            def attempt(lines):
                scratch.write_text('\n'.join(lines)+'\n')
                reject(lambda:c.read(scratch,edge))
            attempt(rows[:-1])
            attempt(rows[:1]+rows[2:3]+rows[1:2]+rows[3:])
            # Incorrect product with a correct inverse. The direct controls
            # catch a bad first row. The opposite traversal catches a bad end.
            for i in [1,last,2*last]:
                values=list(map(int,rows[i].split(',')))
                values[-2]=c.Y-values[-2]
                values[-1]=c.Y-values[-1]
                require(values[-2]*values[-1]%c.Y==1,'control')
                attempt(rows[:i]+[','.join(map(str,values))]+rows[i+1:])


def original_controls(path):
    # --test has two extra translated samples before its final checkpoint.
    keys=SMALL[:9]+(2*512**2,3*512**2,4*512**2)
    require(verify_rows(path,keys)==SMALL[-1],'small controls')
    test=list(DictReader(path.read_text().splitlines()))
    original=list(DictReader(c.ARCHIVE.read_text().splitlines()))
    require([row for row in test if int(row['K']) in SMALL]==original[:10],
            'common controls')


if __name__=='__main__':
    require(len(argv) in (1,2),'optional --test output')
    if len(argv)==2:
        original_controls(Path(argv[1]))
        print('12 direct products verified and all 10 shared controls matched.')
    gaps()
    negative()
    print('Both cutoff computations, 69 words and damaged-archive controls passed.')
