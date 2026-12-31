"""Cubic classes for the square base of the fixed reduced d=143 sum."""
from csv import DictReader
from hashlib import sha256
from math import isqrt
from pathlib import Path
from sys import argv

import min14_weight143 as m
from min14_cube6500 import SCAN as EARLY, check_scan
from min14_cubetail143 import BLOCKS, HEADER, coverage
from min14_weight143 import K, ROOT, Y, require

ARCHIVE=ROOT/'min14_fourcube143_prefix.csv'
U=10**18
END=135000*U
CHECKPOINTS={
    96:'565d3ca6a670170d62dc10cf70f8f22d28a50f0bfc6194241377de711b79dda9',
    512:'84c104e2d9084b38f70ccca106abd30593be78a913bf1f73264f34d7f9d58309',
    2048:'385c1b441428dbb64715ced446581a6ba16900fc08d4fa8dd2afc118d1116e8e',
    4096:'edb4959b1fb195c36315e80722658fed121ffba35c8f831153989d591036b9dd',
    6144:'3aa92fcea4d461110572bbf851fc018e073666a3178914470e570ec265bee9b1',
    8192:'531dcda3abb232d5bf3e974b8d0b2d534adbd6c78868e47a1488e74c55a11952',
    10240:'7bea276106a68f578df23779f972acbfb531cc04c76213f77ac73713ae14391e',
    12288:'d494f79a1389794fcf283c746dfd845886bf94c5f54d659dfc496bd770658108',
    14336:'1980c450046865315b833ac557e32b76d0f347c88fe68535b4f5151c6e22be82',
    16384:'7aa9373b1fca81b530ce101b7de69f07c72d1331d00a7170c55c1410de2c0eb1',
}


def scope():
    check_scan(EARLY)
    require(K==192*2**44 and m.old.RULE[3,2]==6500*U,'old lower bound')
    cap=isqrt(Y//K**12)
    require(134937*U<cap==134937592297110235738705<END,'upper endpoint')
    require((134937*U)**2*K**12<Y<END**2*K**12,'crossing')
    rows=list(DictReader(m.ORDERS.read_text().splitlines()))
    require(m.ORDERS.read_text().splitlines()==list(m.report()),'previous table')
    targets=set()
    for row in rows:
        es=tuple(map(int,row['exponents']))
        if not row['remaining_orders']:
            continue
        for js in m.peak.allocations(es):
            if sum(js)>=4:
                require(sum(js)==4 and sum(es)==14 and row['original_50']=='1','support')
                targets.update(row['remaining_orders'].split())
    require(targets=={'33332','3362','3632','6332','392','932'},'targets')
    return targets


def archive():
    lines=ARCHIVE.read_bytes().splitlines(keepends=True)
    require(len(lines)==max(CHECKPOINTS)+1,'archive length')
    for n,digest in CHECKPOINTS.items():
        require(sha256(b''.join(lines[:n+1])).hexdigest()==digest,('saved prefix',n))
    return coverage([ARCHIVE],True)


def verify(paths,partial):
    prefix=archive()
    data=coverage(paths or [ARCHIVE],partial)
    require(prefix.items()<=data.items(),'changed archived rows')
    scope()
    print('Blocks',len(data),'of',BLOCKS,'Totals',tuple(map(sum,zip(*data.values()))))
    if partial:
        print('Prefix only. No new global floor or order exclusion.')
        return
    require(len(data)==BLOCKS,'complete sweep required')
    print('Full coverage. Replay the C++ computations to establish the counts.')


if __name__=='__main__':
    partial=argv[1:2]==['--prefix']
    verify(argv[2:] if partial else argv[1:],partial)
