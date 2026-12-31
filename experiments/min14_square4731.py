"""Check the disjoint d=143 square-class extension and the 1400-unit input."""
from csv import DictReader
from hashlib import sha256
from pathlib import Path
from sys import argv

import min14_order1400 as old
import min14_odd143 as odd
from min14_order1400 import BHEAD, IHEAD, rows, text
from min14_odd143 import K, ROOT, U, Y, require

BLOCKS=ROOT/'min14_square4731_prefix.csv'
BINS=ROOT/'min14_square4731_bins.csv'
START,END=1400,4731
CUT=END*U
CHECKPOINTS={
    4:'d0b2fda007e200fee7bf478d053e59db54db0a7c42e61cde346bb030fd26bb16',
    8:'e91d1bb8736c509d8e2867636b0496b3efb93b4fced1f943e35d480e3c8344bf',
    12:'cb3c40415a50ab5fc502c2bd8225d3e8362690e8e855837816d5e3d40184a56e',
    16:'f48dff330f8bc20e52a72a6a992834fb5defcae494acaff2f9f8d5b341fbde8b',
    20:'c0630c281b31cb4c99ef744b4cd5a27715d3eb366186874672531a8d5807e631',
    24:'2b624e28ff1700d2c2b90efc02ec15b23489138fa57d19bc9074e057feda2e00',
    28:'5be93923f1c20b38dfa7a7bbf13e8c694abcc5dc46717e1ec2bc2e220cc4e6e4',
    32:'c96961d0865a4c00dcdcd29e2d18b7051bc7428944dfa86c0a2dff21fd37f619',
    36:'e46a2f5cb82dace8e957f535e8e38ed1f3a2636aa7e6d32951151e95952c83f3',
    40:'99b83edb34a142426a84033c1164cf103fd43058068c1ff9dca59c39dc94e3d9',
    44:'5a0678a92712d93f9614de6364fdd0b5bdbbd506e447c7fb67106923b473d791',
    48:'bdbe72b70f46836a8fc9be22e0231a8542a949cbb42f5e8787b3060983103392',
    52:'a55d04216c7e95910cb68d162f5a21104f98064deea6b233323d469e4ec8ab28',
    56:'dc163426a2a91160f1b53b640297de80d494780f1ae2e7be92544ae0f7ddef08',
    60:'1d89247cf6d063ce7dd05501adc0a83d9518ed7faeffca0cbcb70a91f340d77a',
    64:'92fca9340ab1448bc1c958e6519707f76f10612e62c5ae9b3fe507d3a2696d7f',
    68:'a011db9134142c4d5d72c4f3775b13ed7ef9007bc0eb688d60098564f798aafd',
    71:'17c4fffe7be169d1ae70f8539a36c2b3851bef2372d53b1bd5dc3f1c8de5cfa8',
}
BIN_SEAL='5ffe3c8cf02026f128dc931499d76c5e7dd20e1962e5ecab41e52aad7b3caec9'


def parts(paths):
    require(paths and len(paths)%2==0,'expected block and bin file pairs')
    blocks=[]
    sums=[0]*END
    for output,counts in zip(paths[::2],paths[1::2]):
        for p in (output,counts):
            require(Path(p).read_bytes().endswith(b'\n'),('truncated',p))
        part=rows(output,BHEAD)
        bins=rows(counts,IHEAD)
        require(part and len(bins)==END,'partial coverage')
        require(sum(r[4] for r in part)==sum(t for _,t in bins),'batch and bin totals')
        for j,(i,t) in enumerate(bins):
            require(i==j+1 and t>=0 and (i>START or not t),('raw bin',j))
            sums[j]+=t
        blocks.extend(part)
    return blocks,list(enumerate(sums[START:],START+1))


def validate(blocks,bins):
    before=old.rows(old.BLOCKS,BHEAD)
    old.square(before,old.rows(old.BINS,IHEAD))
    require(0<len(blocks)<=len(before)==71,'block count')
    for k,(a,b,n,x,t,h) in enumerate(blocks):
        require((a,b,n)==before[k][:3] and (a,b)==(61*k,61*k+61),'wrong CRT rows')
        require(n>=x>=0 and n>t>0 and h==0,('counts',k))
    require(len(bins)==END-START,'length')
    require(all(i==j and t>0 for j,(i,t) in enumerate(bins,START+1)),'bin indices')
    require(sum(r[4] for r in blocks)==sum(t for i,t in bins),'totals')
    if len(blocks)==71:
        require(sum(r[2] for r in blocks)==15602932800,'all left rows')
    return text(BHEAD,blocks).encode('ascii'),text(IHEAD,bins).encode('ascii')


def control(main,wide):
    a,b=parts(main)
    c,d=parts(wide)
    validate(a,b)
    validate(c,d)
    signature=lambda data:[r[:3]+r[4:] for r in data]
    require(len(a)==4 and signature(a)==signature(c) and b==d,'wider windows')
    return a,b


def archive(paths=()):
    blocks,bins=rows(BLOCKS,BHEAD),rows(BINS,IHEAD)
    data,counts=validate(blocks,bins)
    require(data==BLOCKS.read_bytes() and counts==BINS.read_bytes(),'canonical CSV')
    require(len(blocks)==max(CHECKPOINTS) and sha256(counts).hexdigest()==BIN_SEAL,'archive')
    for n,digest in CHECKPOINTS.items():
        require(sha256(text(BHEAD,blocks[:n]).encode('ascii')).hexdigest()==digest,('prefix',n))
    if paths:
        require(validate(*parts(paths))==(data,counts),'raw comparison')
    return blocks


def targets():
    require(K==192*2**44 and old.L==START*U,'input bounds')
    z=4730968027384675461005
    require(CUT-U<z<CUT and K**8*z**5<Y<K**8*(z+1)**5,'crossing')
    gone=set()
    require(odd.ORDERS.read_text().splitlines()==list(odd.report()),'previous table')
    for r in DictReader(odd.ORDERS.read_text().splitlines()):
        for w in r['remaining_orders'].split():
            es=list(map(int,w))
            indices=[i for i,e in enumerate(es) if e%2]
            if sum(es)>=13 and len(indices)==1:
                i=indices[0]
                if es[i]>=5 or i<len(es)-1:
                    require(sum(es[i:])>=5 and sum(es)==13,'odd prime')
                    gone.add(w)
    require(gone==set('222232 22225 22432 2245 24232 2425 2632 265 42232 4225 4432 6232 625 832'.split()),
            'scope')
    return gone


ORDERS=ROOT/'min14_square4731_orders.csv'


def propagated():
    from math import gcd
    from min14_order1400_tests import words
    rules={**odd.prev.m.old.RULE,(3,2):odd.prev.END,(5,3):odd.A,(2,1):CUT}
    for w in words(14):
        limit=K
        room=Y-1
        for i,e in enumerate(w):
            other=gcd(*(w[:i]+w[i+1:]))
            for (d,r),bound in rules.items():
                if other%d==0 and e%d==r:
                    limit=max(limit,bound)
            room//=limit**e
        if room:
            require(max(w)<=8,'encoding')
            yield ''.join(map(str,w))


def report():
    require(len(archive())==71,'full square sweep required')
    lost=targets()
    live=set(propagated())
    original=list(DictReader(odd.ORDERS.read_text().splitlines()))
    before={w for row in original for w in row['remaining_orders'].split()}
    require(live==before-lost and len(before)==299,'two derivations')
    gone=set()
    canonical=set()
    multiple=set()
    families=set()
    yield 'exponents,original_50,decision,removed_here,remaining_orders,power_pairs'
    for row in original:
        code=row['exponents']
        oldnames=set(row['remaining_orders'].split())
        kept=oldnames&live
        row['removed_here']=' '.join(sorted(oldnames-kept))
        row['remaining_orders']=' '.join(sorted(kept))
        if oldnames and not kept:
            require(row['original_50']=='0' and row['decision']=='open','excluded list')
            row['decision']='five_factors'
            row['power_pairs']=''
            gone.add(code)
        if kept:
            es=tuple(map(int,code))
            if row['original_50']=='1':
                canonical.update(kept)
            if any(e in (6,8) for e in es):
                multiple.add(code)
            families.add(tuple(sorted({next(i for i in range(2,e+1) if e%i==0) for e in es})))
        yield ','.join(row.values())
    require(gone=={'22225','2245','256'} and len(families)==7,'families')
    require(multiple=={'236','238','2236'},'double representations')
    labels=lambda ws:{''.join(sorted(w)) for w in ws}
    require((len(live),len(labels(live)),len(canonical),len(labels(canonical)))==(285,46,144,24),
            'counts')


def limits():
    from math import isqrt
    p=isqrt(Y//(K**8*CUT**3))
    require(p==4730920068866827753369 and CUT-p==79931133172246631,'prime gap')
    z=odd.prev.END
    r=165843580163850466786
    require(z==135000*U and r**6*z**2*CUT**3<Y<(r+1)**6*z**2*CUT**3,'sixth power')
    require(CUT>28*r and z>814*r,'prime order')
    require((z*K**3)**5>Y*K**6 and (CUT*K**2)**5>Y*K**2,'base separation')


def check(paths=()):
    data=archive(paths)
    require(len(data)==71,'coverage')
    require(ORDERS.read_text().splitlines()==list(report()),'orders')
    limits()
    print('Checked 71 square blocks. Through 139:',sum(r[4] for r in data))
    print('Canonical 24 of 50 / 144 orders. Overall 46 lists / 285 orders. d=143 OPEN.')
    print('Raw output matched.' if paths else 'Archive only. Replay the C++ sweeps separately.')


if __name__=='__main__':
    check(argv[1:])
