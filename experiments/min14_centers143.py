"""Fixed d=143. Check translated factorial records and bounds on the spread of factors."""
from csv import DictReader, reader
from hashlib import sha256
from math import comb, factorial, gcd
from pathlib import Path
from sys import argv

from min14_long143 import ARCHIVE, prefix, validate
from min14_order143 import audit, K, TABLE
from min14_sum143 import iroot, Y, require

ROOT=Path(__file__).resolve().parent
CORE=ROOT/'min14_centers143.csv'
EDGES=ROOT/'min14_centers143_edges.csv'
ORDERS=ROOT/'min14_centers143_orders.csv'
DIGESTS=('3e49c2f1b0d3bbaa303352a600d104fcc1429465ef20b5ad7ccb19ffb2e4a186',
         '8a24e46602fa0bca74d2727975af2786d11887fd3367efc4eec1abf592a38904')
HEADER='n reverse lower_exclusive upper_inclusive product_mod_Y inverse_mod_Y'.split()
L=1<<34
D=110*10**9
LOW={11:113387136612,12:103079215215,13:111669145399,
     14:103079279630,15:110441003870}


def fixed(replay=None):
    require(sum(factorial(i) for i in (14,17,24,143))==959920164403200*Y,'sum')
    require(validate(replay=replay)==27,'factorial coverage')
    require(sha256(prefix(ARCHIVE.read_bytes(),20)).hexdigest()==
            'ae1793da9a9583c41acd3f1543543b2ef63149e30a8239bdfeaa7ac74e793bbf','20H')
    require(K==27*2**44 and K**15<Y<K**16,'weight')
    require(Y%2 and pow(2,Y-1,Y)!=1,'composite')
    for e,m in ((2,13),(3,43),(7,43)):
        require(Y%m not in {pow(x,e,m) for x in range(m)},('common exponent',e))


def segments(edge):
    for n in range(15,10 if edge else 1,-1):
        c=iroot(Y,n)
        require(c**n<Y<(c+1)**n and c>3*L,(n,c))
        if edge:
            yield n,c-3*L,c-2*L
            yield n,c+2*L,c+3*L
        else:
            yield n,c-2*L,c+2*L


def layout(edge):
    for n,lo,hi in segments(edge):
        lengths=[2**16,2**24,2**32,L]
        if not edge:
            lengths.append(4*L)
        require(hi-lo==lengths[-1],n)
        for rev in [0,1]:
            for k in lengths:
                yield (n,rev,hi-k if rev else lo,hi if rev else lo+k)


def read(path,edge):
    with path.open() as f:
        header,*rows=reader(f)
    require(header==HEADER,'factorial columns')
    values=[tuple(map(int,r)) for r in rows]
    require([r[:4] for r in values]==list(layout(edge)),('incomplete records',path))
    ends={}
    for n,rev,lo,hi,r,u in values:
        require(0<r<Y and 0<u<Y and gcd(r,Y)==1 and r*u%Y==1,('inverse',n,rev,hi-lo))
        if hi-lo==2**16:
            value=1
            for i in range(lo+1,hi+1):
                value=(value*i)%Y
            require(r==value,('direct control',n,rev,lo))
        if hi-lo==(L if edge else 4*L):
            key=(n,lo,hi)
            if not rev:
                ends[key]=(r,u)
            else:
                require(ends[key]==(r,u),('opposite directions',n,lo))
    require(list(ends)==list(segments(edge)),'endpoints')
    return ends


def join(core,edges):
    require(len(core)==14 and len(edges)==10,'segment count')
    for n in range(2,16):
        c=iroot(Y,n)
        margin=(3 if n>=11 else 2)*L
        pos=c-margin
        r=u=1
        for (k,lo,hi),(v,w) in sorted({**core,**edges}.items()):
            if k==n:
                require(pos==lo,('adjacent',n))
                pos=hi
                r=r*v%Y
                u=u*w%Y
        require(pos==c+margin and r*u%Y==1,('joined',n))


def short_products():
    # Sum W >= w with the correct residue mod 4. Clear denominators in
    # the second-moment and higher-degree error bound at W = w.
    d=600*10**9
    for n in range(2,11):
        t=n**n*Y
        z=iroot(t,n)
        w=z+1+(n+Y-2-z)%4
        require(z**n<t and w>z>=w-4 and (w-n-Y+1)%4==0,'sum')
        higher=sum(comb(n,k)*(n*d)**k*w**(n-k) for k in range(3,n+1))
        require(8*(w**n-t-higher)>n**3*d*d*w**(n-2),('spread',n))
        # If even consecutive gaps are at most g, the sum of squared
        # pair differences is bounded by g^2 times the index sum below.
        g=6*L
        pairs=sum((j-i)**2 for i in range(n) for j in range(i+1,n))
        require(12*pairs==n*n*(n*n-1),'index sum')
        higher=sum(comb(n,k)*(n*(n-1)*g)**k*w**(n-k) for k in range(3,n+1))
        require(2*(w**n-t-higher)>n*pairs*g*g*w**(n-2),('consecutive',n))


def long_products():
    cuts=set()
    for n in range(11,16):
        center=iroot(Y,n)
        a,b=center-3*L,center+3*L+1
        def possible(i,d):
            return (b-d)**i*b**(n-i)<=Y<=a**i*(a+d)**(n-i)
        for i in range(1,n):
            if possible(i,D):
                cuts.add((n,i))
        lo=LOW[n]
        require(10**11<lo<b and not any(possible(i,lo-1) for i in range(1,n))
                and any(possible(i,lo) for i in range(1,n)),('threshold',n))
    require(cuts=={(12,6),(14,7)},'equal weights')
    require(min(LOW.values())==103079215215,'uniform')
    return cuts


def compositions(s):
    if s==0:
        yield ''
    for k in range(2,s+1):
        for v in compositions(s-k):
            yield str(k)+v


def odd_part(v,w):
    # The squarefree part is the product of the primes of odd exponent.
    n=sum(map(int,v+w))
    count=tuple(sum(int(e)%2 for e in word) for word in (v,w))
    c=iroot(Y,n)
    a,b=c-3*L,c+3*L+1
    if n==12:
        require(set(count)=={0,2} and 585175847*10**30<(b-D)**2<a*a
                and a*a<b*b<(a+D)**2<585175853*10**30,'two primes on the same side')
    else:
        require(n==14 and count==(1,1) and
                16947379*10**26<(b-D)*b<a*(a+D)<16947386*10**26,
                'one prime on each side')


def orders():
    # First derive the restricted ordered words without the list archives.
    result={}
    for n,s in sorted(long_products()):
        require(n==2*s and s in (6,7),'blocks')
        words=list(compositions(s))
        for v in words:
            for w in words:
                if gcd(*map(int,v+w))>1:
                    continue
                odd_part(v,w)
                key=''.join(sorted(v+w))
                result.setdefault(key,set()).add(v+'|'+w)
    require(len(result)==11 and sum(map(len,result.values()))==69,'complete order count')
    # Then intersect the historical 50 and independently split remaining orders.
    old={r['exponents'].replace(' ',''):r['decision']
         for r in DictReader(TABLE.read_text().splitlines())}
    archived=audit()
    require(archived==(ROOT/'min14_order143.csv').read_text().splitlines(),'order archive')
    live={row['exponents']:row for row in DictReader(archived)}
    require(len(old)==50 and len(live)==61 and set(result)<=live.keys(),'list totals')
    canon=set(result)&old.keys()
    require(canon==set('2334 3344 22233 22334 222233'.split()) and
            sum(len(result[k]) for k in canon)==31,'canonical counts')
    yield 'exponents,original_50,overall_decision,orders_with_spread_at_most_110000000000'
    for k in sorted(live.keys()|old.keys(),key=lambda x:(len(x),x)):
        orders=set()
        if k in live:
            for w in live[k]['remaining_orders'].split():
                for j in range(1,len(w)):
                    a=sum(map(int,w[:j]))
                    b=sum(map(int,w[j:]))
                    if a==b and a in (6,7):
                        orders.add(w[:j]+'|'+w[j:])
        require(orders==result.get(k,set()),('restricted orders',k))
        yield ','.join((k,str(int(k in old)),old.get(k,'open'),' '.join(sorted(orders))))


def check(replays):
    require(len(replays) in (0,3),'supply central, outer and original --long outputs')
    fixed(Path(replays[2]) if replays else None)
    join(read(CORE,False),read(EDGES,True))
    for path,digest in zip((CORE,EDGES),DIGESTS):
        require(sha256(path.read_bytes()).hexdigest()==digest,('archive',path))
    for expected,raw in zip((CORE,EDGES),replays):
        require(expected.read_bytes()==Path(raw).read_bytes(),('replay',raw))
    short_products()
    require(ORDERS.read_text().splitlines()==list(orders()),'order table')


if __name__=='__main__':
    check(argv[1:])
    print('Three outputs matched' if len(argv)>1 else 'Archives only. Run all three C++ computations separately.')
    print('Every nontrivial factorization has a consecutive gap above 103079215104.')
    print('Its spread is at least 103079215216.')
    print('At most 110000000000 and powerful gives 11 lists, 69 orders. Canonical 5 lists, 31 orders.')
