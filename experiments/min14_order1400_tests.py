"""Independent order enumeration and replay controls at d=143."""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from math import gcd
from pathlib import Path
from sys import argv

import min14_order1400 as m
from min14_order1400 import K, L, F, U, Y, Z, require

DIGESTS=[
    '9e62465871b1c72770f0546cc49c445cab0f56dd52350a78467cf6f99344f0ce',
    'c9580bc7389c9a619a622f37e054d4722fca65126047d33dea519eae0313d385',
    'f8f98cbb110039c293f97fc05f9ecb889320a931e14fe61ffaaeacb1dda9454e',
    'e3231cd0e80563cd2f6a9086704d2c1343652e4e275a1f290a1872a2f61fc94a']


def words(n=15,w=()):
    if len(w)>1 and gcd(*w)==1:
        yield w
    for e in range(2,n+1):
        yield from words(n-e,w+(e,))


def enumerate_orders(rules):
    result=set()
    for w in words():
        room=Y-1
        floor=K
        for i,e in enumerate(w):
            other=gcd(*(w[:i]+w[i+1:]))
            for (d,r),h in rules.items():
                if other%d==0 and e%d==r:
                    floor=max(floor,h)
            room//=floor**e
            if not room:
                break
        if room:
            require(max(w)<=9,w)
            result.add(''.join(map(str,w)))
    return result


def compare():
    ninth={}
    for row in DictReader(m.old.TABLE.read_text().splitlines()):
        w=tuple(map(int,row['increasing_order']))
        js=tuple(map(int,row['y_exponents']))
        canonical=all((j==0 and e%2==0) or (j%2==1 and e==3*j)
                      for e,j in zip(w,js))
        require(canonical==(row['canonical_23']=='1'),row)
        if canonical and row['list']=='239':
            ninth[row['increasing_order']]=row['y_exponents']
    require(ninth=={'392':'130','932':'310'},'coprime ninth powers')
    entries=list(DictReader(m.ORDERS.read_text().splitlines()))
    require(len(entries)==81 and sum(int(r['original_50']) for r in entries)==50,'scope')
    new=enumerate_orders(m.RULES)
    square=enumerate_orders({**m.NEW,(2,1):L})
    before=enumerate_orders(m.NEW)
    require((len(before),len(square),len(new))==(432,423,422),'stages')
    require(new<square<before and square-new=={'255'},'fifth change')
    require(new=={w for r in entries for w in r['remaining_orders'].split()},'new table')
    require(before-new=={w for r in entries for w in r['newly_excluded_orders'].split()},'delta')
    canon=lambda w:all(int(e)%2==0 or int(e)%3==0 for e in w)
    require(set(filter(canon,before-new))=={'362','3224','3242','3422','32222'},'five')
    require(Counter(w[-1] for w in new if canon(w))=={'2':84,'3':92,'4':24},'largest')
    require(Counter(w[-1] for w in new)=={'2':153,'3':155,'4':39,'5':59,'7':16},'all')
    require({''.join(sorted(w)) for w in new}=={''.join(sorted(w)) for w in before},'lists')
    # No prime of exponent 3 in 25 or 255. Check the complete old middle range.
    old={r['increasing_order'] for r in DictReader(m.old.TABLE.read_text().splitlines())
         if r['comparison']=='middle'}
    middle={w for r in entries for w in r['remaining_middle_orders'].split()}
    require(middle=={w for w in old if '3' in w} and old-middle=={'25','255','525','552'},'band')
    require(len(middle)==60 and sum(map(canon,middle))==34,'middle totals')
    require(Y<min(L**11,Z**2*L**9,F**12) and K**16>Y,'short proof')


def rejected(fn):
    try:
        fn()
    except ValueError:
        return
    raise ValueError('incorrect data accepted')


def archives():
    for path,expected in zip((m.BLOCKS,m.BINS,m.FIFTH,m.HITS),DIGESTS):
        require(sha256(path.read_bytes()).hexdigest()==expected,path)
    b=m.rows(m.BLOCKS,m.BHEAD)
    v=m.rows(m.BINS,m.IHEAD)
    rejected(lambda:m.square(b[:37]+b[38:],v))
    rejected(lambda:m.square(b,v[:-1]))
    rejected(lambda:m.square(b,v[:1]*2+v[2:]))
    rejected(lambda:m.square(b,[(447,v[0][1]+1)]+v[1:]))
    f=m.rows(m.FIFTH,'lower_units,upper_units,'+m.FHEAD)
    h=m.rows(m.HITS,m.HHEAD)
    rejected(lambda:m.fifth(f[:-1],h))
    rejected(lambda:m.fifth(f,h[1:]))
    rejected(lambda:m.fifth(f,[h[0][:-1]+(601,)]+h[1:]))
    for _,_,x,p in h:
        # Use the character test directly instead of enumerating fifth powers.
        require(gcd(x,p)==1 and (p-1)%5==0 and pow(Y*pow(x,-2,p),(p-1)//5,p)!=1,x)


def wide(files):
    a,b,c,d=map(Path,files)
    r=m.rows(a,m.BHEAD)
    require(r==m.rows(m.BLOCKS,m.BHEAD)[37:38],'64 words')
    require(m.rows(c,m.BHEAD)==[(2257,2318,219761315,0,43559681,0)],'80 words')
    require(b.read_bytes()==d.read_bytes() and sha256(b.read_bytes()).hexdigest()==
            '627312eaed748d93f9db39ab1a82405cbe630656ce5cb8892d89e9d9d4ef8e7d','second read')


if __name__=='__main__':
    require(len(argv) in (1,5),'optional 64 and 80 word blocks and bins')
    compare()
    archives()
    if len(argv)==5:
        wide(argv[1:])
        print('Both widths matched all interval counts in block 37.')
    print('Orders, local witnesses, digests and corruption tests passed.')
