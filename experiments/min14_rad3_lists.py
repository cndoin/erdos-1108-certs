"""Radical comparisons at d=143. Check all 50 original cases and the other 31."""
from collections import Counter
from csv import DictReader, reader
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
from sys import argv

from min14_rad3 import CASES, D, H, HEADER, S, Y, constants, require
from min14_order143 import K, L, NEW, TABLE, Z, audit, prior
from min14_sum143 import iroot

ROOT=Path(__file__).resolve().parent
ORDER=ROOT/'min14_order143.csv'
OUTPUT=ROOT/'min14_rad3_lists.csv'
RAD=ROOT/'min14_rad3.csv'
FIFTH=ROOT/'min14_rad3_fifth.csv'
FLOORS={1:2*10**204,5005:10**213,30030:10**216}
CLOSE={1:10**202,5005:10**210,30030:10**215}
LIMITS={1:(11492165744157687,896664010342505787684,585),
        5005:(29058387824162130,2267249806569056745134,57),
        30030:(5200596842933781,405771037868142551766,4249)}
DIGESTS=['dbc67cb7412233361975984d9a1ff1e76e8678bc990393dab4ebce9050e4d1bf',
         '8ad34eb00d8ce615d7a5505db23bb85c704aa185a61346331dc418446dd9b596']


def check_inputs(replays):
    require(S==D*Y and K==27*2**44 and L==446*10**18,'fixed inputs')
    require(ORDER.read_text().splitlines()==audit(),'orders and older archives')
    for path,digest in zip((RAD,FIFTH),DIGESTS):
        require(sha256(path.read_bytes()).hexdigest()==digest,path)
    with RAD.open() as f:
        head,*rows=reader(f)
    require(head==HEADER.split(',') and len(rows)==3,'cube inputs')
    for row,(c,d,gap) in zip(rows,CASES):
        _,_,g,z=constants(c,d,gap)
        *prefix,u,v,w,h=map(int,row)
        require(prefix==[c,d,g,z,H] and u>v>w>h==0,'offset counts')
    if replays:
        require(len(replays)==4,'supply both offset runs and both fifth-exponent runs')
        for path,raw in zip((RAD,RAD,FIFTH,FIFTH),replays):
            require(path.read_bytes()==Path(raw).read_bytes(),('replay mismatch',raw))


def side(es,c,d):
    # Compare (c * rad Y)^3 against dY/2 and 2dY.
    h=prior.floors(es,NEW)
    u,v=min(es),max(es)
    require(u<v,es)
    high=prod(t**(e-u) for t,e in zip(h,es))
    low=prod(t**(v-e) for t,e in zip(h,es))
    if (Y*low*c**v)**3 >= (2*d*Y)**v:
        return 'above'
    if (Y*c**u)**3*2**u <= (d*Y)**u*high**3:
        return 'below'
    return 'middle'


def canonical_fourth(es):
    # Exact separation using the same inequalities with the fourth power.
    m,n=min(es),max(es)
    hs=prior.floors(es,NEW)
    if n<8:
        require((Y*prod(t**(n-e) for t,e in zip(hs,es)))**4 >= (1800*10**18*Y)**n,es)
        return 'large'
    require(es in ((2,3,8),(2,3,9)),es)
    require(Y**4 <= (1530543828697548*Y)**m*prod(t**(e-m) for t,e in zip(hs,es))**4,es)
    return 'small'


def fourth_checks():
    t=1530543828697548
    require(4**6*Y<Z**8*L**3 and 16*L>1800*10**18,'sixth exponent')
    require((t-1)*K**12*L**2<Y<t*K**12*L**2 and 167*Y<K**16,'upper')
    require(1800*10**18>10**6*t and 1800*10**18*Y>(29*10**62)**4
            and t*Y<(9*10**61)**4,'fourth-root gap')
    require(30030**4*t<13*10**17*D and 30030**4*1800*10**18>15*10**23*D,'full radical')
    require(Y<K**10*(41*10**27)**3 and 41*10**27<K**2,'8 versus 9')


def table():
    fourth_checks()
    old={r['exponents'].replace(' ',''):r['decision'] for r in DictReader(TABLE.read_text().splitlines())}
    require(len(old)==50,'historical family')
    live={r['exponents'] for r in DictReader(ORDER.read_text().splitlines())}
    require(len(live)==61 and {k for k,v in old.items() if v=='open'}==
            {k for k in live if prior.family(tuple(map(int,k)))==(2,3)},'canonical')
    yield 'exponents,original_50,decision,rho4_over_Y_if_canonical,Y_cube,F_cube,S_cube'
    counts=Counter()
    common=set('25 225 234 235 2225 2235 2334 2335 22335 23334'.split())
    for k in sorted(live|old.keys(),key=lambda x:(len(x),x)):
        es=tuple(map(int,k))
        fields=[k,str(int(k in old)),old.get(k,'open')]
        if k not in live:
            yield ','.join(fields+['']*4)
            continue
        cols=[canonical_fourth(es) if k in old else '']
        for c,d,_ in CASES:
            s=side(es,c,d)
            require((s=='middle')==(k in common or (c==30030 and k=='2234')),(k,c))
            cols.append(s)
            counts[c,k in old,s]+=1
        yield ','.join(fields+cols)
    for c,d,_ in CASES:
        j=int(c==30030)
        require([counts[c,True,s] for s in ('below','middle','above')]==[11,3+j,16-j],c)
        require([counts[c,False,s] for s in ('below','middle','above')]==[22,7,2],c)


def parameters(c,d):
    den=gcd(d,c**3)
    a,b=d//den,c**3//den
    require(d==prod(p**e for p,e in {2:11,3:5,5:2,7:3,11:3,13:2}.items() if c%p==0),c)
    require(c==prod(p for p in (2,3,5,7,11,13) if d%p==0),c)
    return a,b


def fourth_exponent(c,d):
    # Y=P^2 Q^3 r^4, Q>L. Bound a*r by substituting bP/(a*r) = R^3/M.
    M=d*Y
    G=FLOORS[c]
    a,b=parameters(c,d)
    upper=iroot(Y*b**2*a**4*M**2//((M-G)**2*L**3),6)
    sep=1+int(a%2==b%2)
    require(G>CLOSE[c] and 2*G<M and sep*M>G*upper,('canonical separation',c))


def fifth_exponent(c,d):
    M=d*Y
    G=CLOSE[c]
    a,b=parameters(c,d)
    # r^9 Q^3 = Y*b^2*M^2 / (a^2*R^6).
    n=Y*b*b*M*M
    den=(M-G)**2*a*a
    h=iroot(n//den,9)
    require(h**9*(M+G)**2*a*a<n<(h+1)**9*den,'Q cannot equal one')
    stop=iroot(n//(den*K**6),9)
    cap=iroot(n//(den*K**3),9)
    lower=a*(stop+1)**2*(M-G)//(M*b*K**2)
    require((stop,cap,lower)==LIMITS[c],('fifth exponent bounds',c))
    # Reconstruct the possible signed differences with small moduli only.
    # Loop over r and a unit u, allowing b to vanish modulo 5 or 13.
    bound=G*a*stop*stop//M
    require(0<bound<256 and gcd(Y,2*5*7*9*13)==1,'signed interval')
    for delta in range(-bound,bound+1):
        if not delta:
            continue
        for p in [2,9,5,7,13]:
            units=[j for j in range(1,p) if gcd(j,p)==1]
            if not any((r**5*(a*r*r-delta)**2*u**3-b*b*Y)%p==0
                       for r in units for u in units):
                break
        else:
            start=max(K,isqrt((abs(delta)*M-1)//(a*G)))
            require(start<stop,'nonempty interval')
            yield (c,delta,start,stop)


def proof():
    expected=[]
    for c,d,_ in reversed(CASES):
        fourth_exponent(c,d)
        expected.extend(fifth_exponent(c,d))
    with FIFTH.open() as f:
        header,*rows=reader(f)
    require(header=='c delta lower_exclusive upper_inclusive through157 through997'.split(),'header')
    values=[tuple(map(int,r)) for r in rows]
    require([r[:4] for r in values]==expected and len(values)==16,'signed coverage')
    require(all(r[4]>0 and r[5]==0 and len(r)==6 for r in values),'fifth sweep')


if __name__=='__main__':
    check_inputs(argv[1:])
    proof()
    require(OUTPUT.read_text().splitlines()==list(table()),'classification')
    print('Four replays matched' if len(argv)>1 else 'Archives only, replay interval checks separately')
    print('50 historical cases and 31 other open lists. No global list removed.')
    print('Only 235 or 2235 in the three narrow ranges if powerful.')
