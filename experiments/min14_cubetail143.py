"""Check raw d=143 cubic slices. Require complete coverage before applying a new floor."""
from csv import reader, DictReader
from math import factorial, prod
from pathlib import Path
from itertools import accumulate
from hashlib import sha256
from sys import argv

from min14_six143_orders import OUTPUT, K, Y, RULES, report, prior, require
from min14_cosets143 import cubic

ROOT=Path(__file__).resolve().parent
BLOCKS=127*139
HEADER='block,rows,through241,through997'
U=10**18
LIMIT=182126*U


def coverage(paths,partial=False):
    data={}
    for path in paths:
        require(Path(path).read_bytes().endswith(b'\n'),'truncated input')
        with Path(path).open() as f:
            it=reader(f)
            require(next(it)==HEADER.split(','),'header')
            for row in it:
                j,n,m,h=map(int,row)
                require(0<=j<BLOCKS and j not in data,('range or duplicate',j))
                require(n>m>0 and h==0,('counts',j))
                data[j]=(n,m,h)
    require(len(data)>0 and sorted(data)==list(range(len(data))),'incomplete prefix')
    require(partial or len(data)==BLOCKS,'cannot raise bound with a partial scan')
    if len(data)==BLOCKS:
        require(sum(r[0] for r in data.values())==76277956608,'total population')
    return data


def scope():
    require(Y*959920164403200==sum(map(factorial,(14,17,24,143))),'fixed sum')
    require(cubic(ROOT/'min14_twocubes.csv')==932629937 and RULES[3,1]==4000*U,'prefix')
    require(K==30*2**44 and RULES[7,3]==183000*U,'other floors')
    require((LIMIT-U)**10<Y<LIMIT**10,'threshold')
    require((183000*U)**3*(181752*U)**7<Y<(183000*U)**3*(181753*U)**7,'seventh')
    require(OUTPUT.read_text().splitlines()==list(report()),'previous orders')
    old=set()
    targets=set()
    for r in DictReader(OUTPUT.read_text().splitlines()):
        for name in r['remaining_orders'].split():
            old.add(name)
            w=tuple(map(int,name))
            if [e%3 for e in w if e%3]==[1]:
                targets.add(name)
    require(len(old)==422,'previous total')
    require(targets==set('34 43 334 343 433 3334 73'.split()),'targets')
    require(181752640278388709727486**7*(183000*U)**3 < Y <
            181752640278388709727487**7*(183000*U)**3,'upper bound for 73')
    return old,targets


def test_floor(name,limit):
    w=tuple(map(int,name))
    h=prior.floors(w,{**RULES,(3,1):limit})
    return prod(max(K,a)**e for a,e in zip(accumulate(h,max),w))<Y


def apply(data):
    require(set(data)==set(range(BLOCKS)),'full scan required')
    old,targets=scope()
    require(all(test_floor(w,4000*U) for w in old),'old floors')
    gone={w for w in old if not test_floor(w,LIMIT)}
    require(gone<=targets and gone=={'73','433'},'new orders')
    require(len({''.join(sorted(w)) for w in old-gone})==60,'lists')
    canonical={w for r in DictReader(OUTPUT.read_text().splitlines())
               if r['original_50']=='1' for w in r['remaining_orders'].split()}
    require(len(canonical)==200 and canonical&gone=={'433'},'canonical changes')
    require(len({''.join(sorted(w)) for w in canonical-gone})==30,'canonical lists')
    print('Conditional on valid C++ replays: 60 lists, 420 orders, 199 canonical.')


if __name__=='__main__':
    partial=argv[1:2]==['--prefix']
    archive=ROOT/'min14_cubetail143_prefix.csv'
    require(sha256(archive.read_bytes()).hexdigest()=='530c39f1b6158b6ecc114a6e7bf55526a3a4f45269b78b94a302751530f39789','prefix digest')
    baseline=coverage([archive],True)
    paths=argv[2:] if partial else argv[1:]
    require(partial or paths,'supply the complete scan or use --prefix')
    data=coverage(paths or [archive],partial)
    require(baseline.items()<=data.items(),'archive mismatch')
    print('Rows supplied:',len(data),'of',BLOCKS,'Totals:',tuple(map(sum,zip(*data.values()))))
    if partial:
        scope()
        print('Prefix mode. No new global bound applied.')
    else:
        apply(data)
