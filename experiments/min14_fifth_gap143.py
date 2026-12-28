"""The fifth power of rad(Y), including the remaining 357 list at 143."""
from csv import reader
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path
from sys import argv

from min14_radical143 import (K, X, Y, check_archives, check_radicals,
                              lower_power, RULES, require)

OUT=Path(__file__).with_suffix('.csv')
DIGEST='7a1baa9ea51b98adfdf4ee39c85965c814cec1a3b65d4d730cd20bcc3daab36b'
STOP=8356608381580584
GAP=11724*10**215
BASE=(2,3,7,25,11,31,41,61,71)
DELTA=[sign*t for t in range(2,121,2) for sign in (-1,1)]


def bounds():
    require(959920164403200*Y==sum(factorial(i) for i in [14,17,24,143]),'fixed sum')
    require(K==27*2**44 and K**15<Y<K**16,'weight')
    live=check_archives()
    check_radicals(live)
    require(len(live)==61 and (3,7) in live and (3,5,7) in live,'lists')
    for es in live-{(3,7),(3,5,7)}:
        m,u=lower_power(es,RULES)
        require(u**5>(Y+GAP)**m,es)
    limit=181752640278388709727486
    require(Y<=X**3*(limit+1)**7 and X**2*Y>limit**2*(Y+GAP),'37')
    require(K**5*STOP**10<Y<=K**5*(STOP+1)**10,'smaller prime')
    require(Y*((STOP+122)**2-STOP**2)>GAP*(STOP+122)**2,'357')
    require(GAP>10**219,'decimal')


def coverage():
    mods=BASE+tuple(p for p in range(101,998) if p%5==1 and
                    all(p%d for d in range(2,isqrt(p)+1)))
    require(mods[len(BASE):len(BASE)+11]==
            (101,131,151,181,191,211,241,251,271,281,311),'masks')
    # Count the possible smaller-prime residues using the original equation.
    # Work out the fifth powers, then test x^3 y^7 against all unit multiples.
    classes={}
    for m in mods:
        units=[t for t in range(1,m) if gcd(t,m)==1]
        require(gcd(Y,m)==1,m)
        allowed={Y*pow(t,-5,m)%m for t in units}
        classes[m]=[pow(t,3,m) for t in range(m)], [pow(t,7,m) for t in range(m)], allowed
    for d in DELTA:
        count=1
        for m in mods:
            cube,seventh,allowed=classes[m]
            n=sum(cube[(x+max(0,d))%m]*seventh[(x+max(0,-d))%m]%m in allowed
                  for x in range(m))
            if not n:
                count=0
                break
            if m in BASE:
                count*=n
        yield d,count


def check(path,replays):
    data=path.read_bytes()
    with path.open() as stream:
        head,*rows=reader(stream)
    require(head=='p_minus_r base_classes through311 through997'.split(),'header')
    values=[tuple(map(int,r)) for r in rows]
    require([r[:2] for r in values]==list(coverage()),'signed coverage')
    require([d for d,n,s,h in values if not n]==
            [-50,50,-62,62,-82,82,-100,100],'empty classes')
    require(all(h==0 and (0<s<n or n==s==0) for d,n,s,h in values),'survivors')
    require(tuple(map(sum,zip(*values)))==(0,32702208,78130,0),'totals')
    require(sha256(data).hexdigest()==DIGEST,'archive')
    require(len(replays) in (0,2),'supply both sweeps')
    for replay in replays:
        require(Path(replay).read_bytes()==data,('replay',replay))


if __name__=='__main__':
    bounds()
    check(OUT,argv[1:])
    print('Both sweeps matched' if len(argv)>1 else 'Archive only, replay both C++ sweeps separately')
    print('If Y is powerful, |rad(Y)^5 - Y| > 11724 * 10^215. The 61 lists remain open.')
