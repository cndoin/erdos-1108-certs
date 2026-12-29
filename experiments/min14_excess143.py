"""Exact radical comparisons at d=143. Replay the two CRT builds separately."""
from csv import DictReader, reader
from itertools import product
from math import factorial, gcd
from pathlib import Path
from sys import argv

import min14_balance143 as balance
import min14_sum143 as full
from min14_six143_orders import K, L, Y, D, OUTPUT, report, require, six

ROOT=Path(__file__).resolve().parent
TABLE=ROOT/'min14_excess143_orders.csv'
SCANS=[ROOT/f'min14_excess143{s}.csv' for s in ('','_alt')]
S=D*Y
F=65**2*77**3*Y
# scale, M, half-width, numerator and denominator of relative gap, cutoff exponent
CASES=[(1,Y,5*10**17,51,10**22,70),
       (77,F,10**18,22,10**21,72),
       (1064448,S,5*10**17,17,10**18,92)]


def interval(case):
    s,m,h,p,q,e=case
    g=full.iroot(m,6)//s
    a,b=g-h,g+h
    require((s*g)**6<m<(s*(g+1))**6,'center')
    require((q+p)*(s*a)**6<q*m<(q-p)*(s*(b+1))**6,'gap')
    require(p*m**5>q*10**{1:1142,77:1189,1064448:1221}[s],'absolute gap')
    require(10**e*m<(s*L*K**2)**6,'repeated prime cutoff')
    require(2*m<(s*K**3)**6,'three factors')
    return a,b


def check_scans(paths):
    require(len(paths) in (0,2),'supply both builds')
    require(Y*D==sum(map(factorial,[14,17,24,143])) and gcd(Y,D)==1,'fixed sum')
    require(K==30*2**44 and L==1400*10**18,'prior certificates')
    require(D==30030**2*1064448 and F==5005**2*77*Y,'scales')
    balance.check_scan(balance.SCAN,balance.CONTROL)
    require(interval(CASES[0])==(balance.A,balance.B),'residual scan')
    for i,path in enumerate(SCANS):
        require(full.read(full.SCANS[2+i],bool(i),True)==full.COUNTS[1],'core counts')
        require(interval(CASES[1])==full.endpoints(77,2),'core interval')
        with path.open() as f:
            header,row=reader(f)
        require(header=='scale lower_exclusive upper_inclusive rows through89 through139 through599'.split(),'columns')
        expect=(1064448,*interval(CASES[2]),[145672800,173638080][i],3623096280,3244821,0)
        require(tuple(map(int,row))==expect,'translated sweep')
        if paths:
            require(path.read_bytes()==Path(paths[i]).read_bytes(),'C++ replay')
    for u,v,_ in full.LIFTS:
        require(u*u*v**3==D and 1064448**6>2*10**16*v**6,'square dominance')


def possible(w,s,m):
    if max(w)>'3':
        return False
    j=w.count('3')
    t=sum(map(int,w))
    slopes=[(w[i:].count('3'),sum(map(int,w[i:]))) for i in range(len(w))]
    for a,b in slopes:
        n=Y**(6*a)*K**(6*max(0,j*b-a*t))*s**(6*b)
        d=m**b*K**(6*max(0,a*t-j*b))
        signs=[u*b-a*v for u,v in slopes]
        if min(signs)>=0 and n>=2**b*d:
            return False
        if max(signs)<=0 and n*2**b<=d:
            return False
    return True


def independent(s,m):
    # Generate words from scratch. For each extreme ray, put all
    # multiplicative slack in a single consecutive ratio of primes.
    out=set()
    for n in range(2,8):
        for w in product('23',repeat=n):
            t=sum(map(int,w))
            if t>15 or len(set(w))<2:
                continue
            ends=[]
            for i in range(n):
                tail=w[i:]
                v=sum(map(int,tail))
                u=tail.count('3')
                num=(s*K**w.count('3'))**(6*v)*Y**(6*u)
                den=m**v*K**(6*t*u)
                ends.append((num*2**v>den,num<den*2**v))
            if all(any(col) for col in zip(*ends)):
                out.add(''.join(w))
    return out


def table():
    rows=list(DictReader(OUTPUT.read_text().splitlines()))
    require(OUTPUT.read_text().splitlines()==list(report()),'prior orders')
    words={w for r in rows for w in r['remaining_orders'].split()}
    require(len(words)==422 and sum(r['original_50']=='1' for r in rows)==50,'scope')
    sets=[]
    for (s,m,*_),counts in zip(CASES,[(18,6),(16,6),(21,8)]):
        keep={w for w in words if possible(w,s,m)}
        require(keep==independent(s,m),'independent enumeration')
        require((len(keep),len({''.join(sorted(w)) for w in keep}))==counts,'band size')
        sets.append(keep)
    yield 'exponents,decision,global_orders,Y_band,F_band,S_band'
    for r in rows:
        here=set(r['remaining_orders'].split())
        if r['original_50']=='1':
            yield ','.join([r['exponents'],r['decision'],str(len(here))]+
                           [' '.join(sorted(here&k)) for k in sets])
        else:
            require(all(not here&k for k in sets),'other family')


if __name__=='__main__':
    six.check()
    full.lift()
    check_scans(argv[1:])
    require(TABLE.read_text().splitlines()==list(table()),'50 cases')
    print('Y, F, S bands: 18, 16, 21 orders. '+('Both raw runs matched.' if argv[1:] else 'Archive only.'))
