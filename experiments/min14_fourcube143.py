"""Cubic classes for the square base of the fixed reduced d=143 sum."""
from csv import DictReader
from hashlib import sha256
from math import isqrt
from pathlib import Path
from sys import argv

import min14_weight143 as m
from min14_cube6500 import SCAN as EARLY, check_scan
from min14_cubetail143 import BLOCKS, coverage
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
    17653:'7a801e7d8038b5e3d9e17eb781032d1aff0fdffe5522d77211f38414e0f35172',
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


ORDERS=ROOT/'min14_fourcube143_orders.csv'


def enumerate_words():
    # Rebuild from compositions and the new floor, without a previous order list.
    from math import gcd
    from min14_order1400_tests import words
    rules={**m.old.RULE,(3,2):END}
    for es in words(14):
        bound=K
        budget=Y-1
        for i,e in enumerate(es):
            other=gcd(*(es[:i]+es[i+1:]))
            for (mod,r),floor in rules.items():
                if other%mod==0 and e%mod==r:
                    bound=max(bound,floor)
            budget//=bound**e
        if budget:
            require(max(es)<=8,'largest exponent')
            yield ''.join(map(str,es))


def report():
    from collections import Counter
    targets=scope()
    fresh=set(enumerate_words())
    previous=list(DictReader(m.ORDERS.read_text().splitlines()))
    before={w for r in previous for w in r['remaining_orders'].split()}
    require(fresh==before-targets and len(before)==307,'orders')
    canonical=set()
    families=set()
    gone=set()
    pairs=Counter()
    yield 'exponents,original_50,decision,removed_here,remaining_orders,power_pairs'
    for r in previous:
        code=r['exponents']
        orig=r['original_50']
        names=set(r['remaining_orders'].split())
        status=r['decision']
        kept=names&fresh
        require(not kept or kept==names,'whole lists')
        if names-kept:
            gone.add(code)
            require(orig=='1' and status=='open','new exclusion')
            status='four_cube_factors'
        power=[]
        if kept:
            es=tuple(map(int,code))
            require(all(''.join(sorted(w))==code for w in kept),'word labels')
            require((orig=='1')==all(e%2==0 or e%3==0 for e in es),'canonical')
            if orig=='1':
                canonical.update(kept)
            families.add(tuple(sorted({next(i for i in range(2,e+1) if e%i==0) for e in es})))
            for i in range(2,8):
                for j in range(i+1,15-i):
                    if m.two_bases(es,i,j):
                        power.append(f'{i}+{j}')
                        pairs[i,j]+=1
            require(power==r['power_pairs'].split(),'power pairs')
        yield ','.join([code,orig,status,' '.join(sorted(names-kept)),
                        ' '.join(sorted(kept)),' '.join(power)])
    count=lambda ws:len({''.join(sorted(w)) for w in ws})
    require(gone=={'23333','2336','239'} and len(families)==7,'removed lists')
    require((count(fresh),len(fresh),count(canonical),len(canonical))==(49,301,24,152),'totals')
    require(pairs=={(2,3):49,(2,5):13,(2,7):2,(3,4):5,(3,5):3,(4,5):1},'pair counts')


def separation():
    L=1400*U
    r=304867493896794564759
    require(m.old.RULE[2,1]==L and Y<K**15,'inputs')
    require(END**2*L**3*r**6<Y<END**2*L**3*(r+1)**6,'sixth-power cap')
    require(L>4*r and END>442*r,'prime ratios')
    require((END*K**3)**5>Y*(456*10**36)**3,'square base')
    require((L*K**2)**5>Y*(160*10**12)**2,'cube base')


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
    separation()
    require(ORDERS.read_text().splitlines()==list(report()),'order table')
    print('24 of 50 canonical lists with 152 orders. Overall 49 lists with 301 orders.')
    print('Replay the C++ products and sieves separately. d=143 OPEN.')


if __name__=='__main__':
    partial=argv[1:2]==['--prefix']
    verify(argv[2:] if partial else argv[1:],partial)
