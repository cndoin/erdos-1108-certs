"""Unconditional separation of the bases of S = U^2 V^3 at d = 143."""
from math import factorial, gcd, isqrt, prod
from pathlib import Path
from sys import argv

from min14_gap143 import Y, require
from min14_sum143 import S, D, LIFTS, iroot, lift

R=10**32
BASE=(8,27,5,7,13,17,19,23)
P=prod(BASE)
TAIL=(11,)+tuple(p for p in range(29,600) if all(p%i for i in range(2,isqrt(p)+1)))
HEADER='c,d,g,z,limit,initial,through139,through211,through599'
ARCHIVE=Path(__file__).with_suffix('.csv')


def parameters(c,d):
    g=gcd(2*c,3*d)
    require(c**2*d**3==D and g in (6,12),'scale')
    z=iroot(3125*S,5)//g
    n={6:31,12:16}[g]*10**12
    a=g*z
    w=g*(z+n)
    require(a**5<3125*S<(a+g)**5,'center')
    error=15*a**3+10*a**2*R+60*a*R**2+72*R**3
    require((w**5-3125*S)*a**3>w**3*R**2*error,'offset limit')
    return g,z,n


def local(c,d,g,z,p):
    require(gcd(Y,p)==1,'local unit')
    a=2*c//g*pow(Y,2,p)
    b=3*d//g*pow(Y,-1,p)
    return {(a*pow(t,3,p)+b*pow(t,-2,p)-z)%p for t in range(1,p) if gcd(t,p)==1}


def reps(good):
    # Use [1,P] representatives, so no zero offset enters the sieve.
    rows=[1]
    step=1
    for p in BASE:
        inv=pow(step,-1,p)
        rows=[r+step*((t-r)*inv%p) for r in rows for t in good[p]]
        step*=p
    return rows


def mask(p,allowed,length):
    tile=sum(1<<j for j in range(p) if P*j%p in allowed)
    copies=((1<<((length//p+2)*p))-1)//((1<<p)-1)
    data=tile*copies
    low=(1<<length)-1
    return [(data>>(r*pow(P,-1,p)%p)) & low for r in range(p)]


def measure(c,d):
    g,z,n=parameters(c,d)
    good={p:local(c,d,g,z,p) for p in BASE+TAIL}
    full,extra=divmod(n,P)
    low=(1<<full)-1
    high=2*low+1
    small=sorted((p for p in TAIL if p<=139),key=lambda p:len(good[p])/p)
    tables=[(p,mask(p,good[p],full+1)) for p in small]
    mid=[p for p in TAIL if 139<p<=211]
    last=[p for p in TAIL if p>211]
    rows=reps(good)
    require(len(rows)=={6:161280,12:645120}[g] and P==730122120,'CRT')
    initial=partial=passed=hits=0
    for r in rows:
        initial+=full+(r<=extra)
        bits=high if r<=extra else low
        for p,table in tables:
            bits&=table[r%p]
            if not bits:
                break
        partial+=bits.bit_count()
        while bits:
            v=bits&-bits
            h=r+P*(v.bit_length()-1)
            require(0<h<=n,'offset')
            bits^=v
            if all(h%p in good[p] for p in mid):
                passed+=1
                if all(h%p in good[p] for p in last):
                    hits+=1
    require(initial>partial>passed>0 and hits==0,'survivors or controls')
    return c,d,g,z,n,initial,partial,passed,hits


def check(paths):
    lift()
    require(S==D*Y==sum(map(factorial,[14,17,24,143])),'fixed input')
    lines=[HEADER]
    print(HEADER,flush=True)
    for c,d,_ in LIFTS:
        row=','.join(map(str,measure(c,d)))
        print(row,flush=True)
        lines.append(row)
    for path in [ARCHIVE,*map(Path,paths)]:
        require(path.read_text().splitlines()==lines,('replay',path))


def candidates(c,d):
    # If the normalized radical ratio is at least 0.9, every exponent
    # is 2 or 3. Work from multiplicities and the prime bound alone.
    from itertools import product
    from min14_weight143 import K
    kept=[]
    for size in range(2,7):
        for word in product('23',repeat=size):
            a=word.count('2')
            b=size-a
            if not a or not b or 2*a+3*b>14:
                continue
            f=K**(2*a+3*b)
            below=above=False
            for i in range(size):
                p=word[i:].count('2')
                q=size-i-p
                e=2*p+3*q
                u=(10*c*K**a)**e*Y**p*f**q
                v=(d*K**b)**e*Y**q*f**p
                below|=u<=11**e*v
                above|=u>=9**e*v
            if below and above:
                kept.append(''.join(word))
    return set(kept)


def radical():
    from min14_weight143 import K, old
    require(K==192*(1<<44) and K**15>Y,'192H bound')
    L=1400*10**18
    require(old.RULE[2,1]==L and 7**2*Y*10**26<L**5*K**10,'nontrivial excess')
    require(3**5*S*1000**2<999**2*10**250,'near equality')
    out=[]
    for c,d,_ in LIFTS:
        require(c<7*d,'lift ratio')
        keep=candidates(c,d)
        require(len(keep)==12 and len({''.join(sorted(w)) for w in keep})==6,'orders')
        out.append(keep)
    require(out[0]&out[1]=={'223','332','2332','3223'},'common labels')
    return out


if __name__=='__main__':
    check(argv[1:])
    for words in radical():
        print('Conditional orders:',*sorted(words))
