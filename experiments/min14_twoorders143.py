"""Cubic classes for the disjoint interval above 135000 units at d=143."""
from csv import DictReader
from hashlib import sha256
from sys import argv

import min14_square4731 as old
from min14_square4731 import K, ROOT, U, Y, require
from min14_cubetail143 import BLOCKS, coverage
from min14_fourcube143 import END, archive

TABLE=ROOT/'min14_twoorders143_prefix.csv'
LIMIT=178745*U
SEALS={
    16:'859453d91290a4879a916e3f9fec9fa0fef45bce8d97155a6845a67b3a2f3d28',
    128:'cb2400294bb3b583031e2f1ca7007c50d05d529bf41102f9ca55c8f2cbcefc87',
    512:'13eec1337d78d482b434563db189340ac8792b5641941290456fdf43016ab598',
    1024:'ba7426fdd122fbdc689042a4053844099ff269fc2db7b5ce993c5f1202f30334',
    2048:'2c0c5e5ca2765d95289a546c55baaf5f16a7451212d90008a09163b068986815',
    4096:'6ea4ebb1da7732f36dfa767a9f30f31736ec3e2b9236379e15378062c14b80e4',
    6144:'257b6a684488c84ecafb06ca8bd40796471afa3a4a20d66d0692d4b373530987',
    8192:'59bc7b5e1259ccec7cc4d2603a95e80dda9642cd9471aeb9722a4837e26d1df7',
    10240:'7f433cd82d269fa5e55aac0524e5c9baef5bf6b6f990d5e78006ba11747e429c',
}


def target():
    cap=178744178759029056166771
    require(END==135000*U and K==192*2**44 and LIMIT-U<cap<LIMIT,'limits')
    require(K**3*cap**8<Y<K**3*(cap+1)**8,'crossing')
    require(old.ORDERS.read_text().splitlines()==list(old.report()),'previous table')
    affected=set()
    for r in DictReader(old.ORDERS.read_text().splitlines()):
        for w in r['remaining_orders'].split():
            es=list(map(int,w))
            if [e%3 for e in es if e%3]==[2]:
                i=next(i for i,e in enumerate(es) if e%3)
                if K**sum(es[:i])*LIMIT**sum(es[i:])>=Y:
                    affected.add(w)
    require(affected=={'3233','353'},'targets')


def check(paths=()):
    target()
    before=archive()
    require(len(before)==BLOCKS,'old interval')
    data=coverage([TABLE],True)
    require(len(data)==max(SEALS)<BLOCKS,'partial coverage only')
    lines=TABLE.read_bytes().splitlines(keepends=True)
    for n,d in SEALS.items():
        require(sha256(b''.join(lines[:n+1])).hexdigest()==d,('prefix',n))
    require(all(before[j][0]==v[0] for j,v in data.items()),'left populations')
    if paths:
        require(coverage(paths,True)==data,'raw replay')
    print('Blocks',len(data),'of',BLOCKS,'Totals',tuple(map(sum,zip(*data.values()))))
    print('Partial coverage only. The square base floor and both orders are unchanged.')


if __name__=='__main__':
    check(argv[1:])
