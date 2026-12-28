"""Archive checks and integer radical bounds for the fixed d=143 residual."""
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
from sys import argv

from min14_powerpairs143 import (K, ROOT, TESTS, U, Y, archives, audit,
                                direct_lists, prior, require, rows, table)

X, W = 183000*U, 353*U
RULES = {**TESTS, (7,3):X, (7,2):W}
FILES = ['min14_seven143.csv','min14_seven143_test.csv']
HASHES = ['36efaf86efaed46b28efa9d3a91184c93952e5a224902c589697346823bac028',
          '43479ac0a42b17db57f8898608106c0ef0b11bc53d93d40bc5f1b1e39952099c']


def check_scans(large,small):
    ms = [m for m in range(2,600) if all(m%i for i in range(2,m))] + [49]
    powers = {m:{pow(i,7,m) for i in range(1,m) if gcd(i,m)==1} for m in ms}

    def record(e,counts,z,h):
        require(h==0 and list(counts)==sorted(counts,reverse=True) and
                counts[-1]>=0 and (counts[-1]>0)==(z!=0),'filter counts')
        if z:
            require(0<z<=RULES[7,e] and Y%z!=0,'example divisor')
            for m in ms:
                require(gcd(z,m)==1 and Y*pow(z,-e,m)%m in powers[m],('example',m,z))

    data = rows(large,'wrap first stop pairs after_five through599 first_survivor divisors')
    require(len(data)==128,'incomplete seventh scan')
    for i,(j,a,b,n,f,t,z,h) in enumerate(data):
        wrap,k = divmod(i,64)
        require((j,a,b)==(wrap,1542240*k,1542240*(k+1)),'left segment')
        record(3,(n,f,t),z,h)
    for j,expected in enumerate([(2311424517,135972,46605),(3372215526603,198520208,68695574)]):
        require(tuple(sum(r[k] for r in data if r[0]==j) for k in (3,4,5))==expected,'wrap totals')
    small_data = rows(small,'e limit_e18 wrap pairs after_first after_second through599 first_survivor divisors')
    require(len(small_data)==2,'incomplete second scan')
    for i,(e,l,j,n,f,g,t,z,h) in enumerate(small_data):
        require((e,l,j)==(2,353,i),'second wrap')
        record(2,(n,f,g,t),z,h)
    require(tuple(sum(r[k] for r in small_data) for k in (3,4,5,6))==
            (6509316142,927683625,132228950,132499),'second totals')


def check_archives(replay=()):
    paths = [ROOT/f for f in FILES]
    check_scans(*paths)
    require([sha256(p.read_bytes()).hexdigest() for p in paths]==HASHES,'seventh digests')
    if replay:
        require(len(replay)==2,'supply both scans')
        for p,q in zip(paths,replay):
            require(p.read_bytes()==Path(q).read_bytes(),('replay differs',p))
    _,before = archives([])
    live = audit(before)
    require((ROOT/'min14_powerpairs143_lists.csv').read_text().splitlines()==
            list(table(before,live)),'input lists')
    require(direct_lists(K,RULES)==live,'seventh list comparison')
    return live


def lower_power(es,rules):
    # R^M = Y times the product of p_i^(M-e_i). The list is nonconstant.
    m = max(es)
    require(min(es)<m,'constant list')
    floors = prior.floors(es,rules)
    return m,Y*prod(h**(m-e) for h,e in zip(floors,es))


def check_radicals(live):
    b = 181752640278388709727486
    require(X**3*b**7<Y<=X**3*(b+1)**7 and b<X,'ordered bases')
    require((W-U)**5<K**7<W**5,'square-seventh threshold')
    a = 6443430010885129277567926911037418402495477417
    require(a**7<Y*K**6<(a+1)**7,'universal floor')
    exceptions,weak = set(),set()
    for es in live:
        m,v = lower_power(es,RULES)
        require(v**7>=(Y*K**6)**m,('universal',es))
        if v**7<(Y*K**7)**m:
            exceptions.add(es)
        if v**5<Y**m:
            weak.add(es)
    require(exceptions=={(3,7),(3,5,7)} and weak=={(3,5,7)},'exception lists')
    require(K**35>8418071**7*Y**2,'fifth-power gap')
    require(Y*1000**7<60127**7*K**15 and Y**2<3616**7*K**30,'exceptional ratio')
    c = 28559458501299527
    require(K**8*c**7<Y<=K**8*(c+1)**7,'seventh prime')


if __name__=='__main__':
    live = check_archives(argv[1:])
    check_radicals(live)
    print('Both replays matched' if argv[1:] else 'Archives only, replay the C++ scans separately')
    print('61 lists. Only (3,5,7) can have Y >= rad(Y)^5 if Y is powerful.')
