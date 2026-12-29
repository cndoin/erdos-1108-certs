"""Compare two perfect powers with product equal to the full d=143 sum."""
from collections import Counter
from csv import DictReader, reader
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

import min14_balance143 as old
from min14_order143 import K, L, Y, Z, require

ROOT=Path(__file__).resolve().parent
D=959920164403200
S=sum(factorial(i) for i in (14,17,24,143))
PS={2:11,3:5,5:2,7:3,11:3,13:2}
LIFTS=[(3120,462,3),(390,1848,1)]
CORE=65**2*77**3*Y
SCANS=[ROOT/f'min14_{name}143{suffix}.csv' for name in ('sum','core') for suffix in ('','_alt')]
COUNTS=[[(10869179602,9720524),(3623066961,3243584)],[(7246155685,6483342)]]


def iroot(t,n):
    a,b=0,1<<((t.bit_length()+n-1)//n)
    while b>a+1:
        mid=(a+b)//2
        if mid**n<=t:
            a=mid
        else:
            b=mid
    require(a**n<=t<b**n,'root')
    return a


def lift():
    require(S==D*Y and gcd(D,Y)==1 and D==prod(p**e for p,e in PS.items()),'valuations')
    def ways(e,m,n):
        return [(i,j) for i in range(e//m+1) for j in range(e//n+1) if m*i+n*j==e]
    # The valuation 2 forces the smaller exponent to equal 2.
    # The valuation 3 then requires the other exponent to be at most 3.
    require([(m,n) for m in (2,3) for n in range(m,4)
             if all(ways(e,m,n) for e in PS.values())]==[(2,3)],'exponents')
    out=[]
    for sol in product(*(ways(e,2,3) for e in PS.values())):
        u,v=[prod(p**ij[k] for p,ij in zip(PS,sol)) for k in (0,1)]
        require(u**2*v**3==D,'scale')
        out.append((u,v))
    require(set(out)=={(u,v) for u,v,q in LIFTS} and len(out)==2,'lifts')
    require(3120**2==64*390**2 and 1848**3==64*462**3,'paired factors')
    require(S==2**11*3**5*CORE and gcd(65*77,Y)==1,'core')
    require((Z*K**3)**4*390**2>10**26*Y*1848**3,'large pair')
    require((L*K**2)**6*462**3>10**68*Y*3120**2,'small pair')
    require(K**6>64**2 and S<10**248,'spacing')


def endpoints(v,units):
    value=CORE if v==77 else S
    gap=10**101 if v==77 else 10**104
    g=iroot(value,6)//v
    delta=units*10**18//2
    a,b=g-delta,g+delta
    require((g*v)**6<value<((g+1)*v)**6,'center')
    require(value-(v*a)**6>gap*(v*a)**3 and
            (v*b)**6-value>gap*(v*b)**3,'endpoints')
    return a,b


def read(path,alt,core):
    with path.open() as f:
        header,*rows=reader(f)
    require(header=='scale lower_exclusive upper_inclusive rows through89 through139 through599'.split(),'header')
    left,right=(([3,5,13,17,23,31,37,43,59],[7,11,19,29,41,47,53]) if alt else
                ([3,5,7,11,29,41,47,53,59],[13,17,19,23,31,37,43]))
    primes=[p for p in range(3,60) if all(p%j for j in range(2,p))]
    require(sorted(left+right)==primes,'coprime partition')
    count=lambda ps:prod((p-1)//2 for p in ps)
    dims=(8*prod(left),prod(right),count(left),count(right))
    require(dims==((1774946392440,4333111937,173638080,22604400) if alt else
                   (1614654342840,4763274217,145672800,26943840)),'CRT')
    lifts=[(65,77,2)] if core else LIFTS
    require(len(rows)==len(lifts),'incomplete scan')
    counts=[]
    for row,(_,v,units) in zip(rows,lifts):
        h,a,b,n,j,k,l=map(int,row)
        require(h==v and (a,b)==endpoints(v,units) and n==count(left),'interval')
        require(j>k>0 and l==0,'survivors')
        counts.append((j,k))
    return counts


@cache
def shortest(exponents):
    # General set partitions of labelled primes. The group containing
    # the first prime is chosen once. A block represents a perfect
    # power precisely when its exponent gcd is at least two.
    if not exponents:
        return 0,1
    first,*rest=exponents
    best,ways=len(exponents)+1,0
    for mask in range(1<<len(rest)):
        d=first
        rem=[]
        for i,e in enumerate(rest):
            if mask>>i&1:
                d=gcd(d,e)
            else:
                rem.append(e)
        if d==1:
            continue
        k,n=shortest(tuple(rem))
        if k+1<best:
            best,ways=k+1,0
        if k+1==best:
            ways+=n
    return best,ways


def coprime():
    # In a shortest decomposition, each anchor power must be in a
    # separate factor. An exponent must join a factor whose anchor divides it.
    bins=Counter()
    canon=set()
    pairs=Counter()
    for r in DictReader(old.ORDERS.read_text().splitlines()):
        es=tuple(map(int,r['exponents']))
        anchor=sorted(set(PS.values()) | ({7} if 7 in es else set()))
        require(set(anchor)<={2,3,5,7,11},es)
        choices=list(product(*[[p for p in anchor if e%p==0] for e in es]))
        require(len(choices)==1+(6 in es),es)
        require(shortest(tuple(sorted(tuple(PS.values())+es)))==(len(anchor),len(choices)),es)
        bins[len(anchor),len(choices)]+=1
        require(all(11 not in z for z in choices),es)
        if any(set(z)=={2,3} for z in choices):
            canon.add(es)
        # Enumerate square-cube assignments independently at every prime.
        local=lambda e:[j for j in range(e//3+1) if (e-3*j)%2==0]
        count=lambda w:prod(len(local(e)) for e in w)
        k=count(es)
        require(k==int(r['square_cube_assignments']) and count(tuple(PS.values())+es)==2*k,es)
        pairs[k]+=1
        require((r['canonical_23']=='1')==(es in canon),es)
    require(bins=={(4,1):48,(4,2):4,(5,1):9} and len(canon)==30,'shortest products')
    require(pairs=={1:55,2:6},'two powers')


def core_orders():
    # A core comparison in [2/3,3/2] lies in the earlier middle range,
    # and it requires x^2/y^3>1. Remove orders forcing the opposite.
    scale=Fraction(77**3,65**2)
    require(1<scale*2/3<scale*3/2<old.UP,'core range')
    left=set()
    orders=Counter()
    for row in DictReader(old.TABLE.read_text().splitlines()):
        if row['canonical_23']!='1' or row['comparison']!='middle':
            continue
        w=tuple(map(int,row['increasing_order']))
        c=[e-6*j for e,j in zip(w,old.canonical_cube(w))]
        if all(sum(c[i:])<=0 for i in range(len(c))):
            continue
        left.add(row['increasing_order'])
        orders[row['list']]+=1
    require(orders=={'23':1,'34':1,'223':2,'233':1,'234':2,'334':1,
                     '2223':1,'2233':3,'2334':9,'22233':8},orders)
    require(len(left)==29,'canonical core orders')
    return ' '.join(sorted(left,key=lambda a:(len(a),a)))


def full_orders(common):
    # Use the actual interval for x^2/y^3 induced by each scaling.
    ways={r['exponents']:int(r['square_cube_assignments'])
          for r in DictReader(old.ORDERS.read_text().splitlines())}

    def outside(w,scale):
        c=[e-6*j for e,j in zip(w,old.canonical_cube(w))]
        for j in range(len(w)):
            m,n=sum(c[j:]),sum(w[j:])
            coeff=[n*t-m*e for t,e in zip(c,w)]
            s=[sum(coeff[i:]) for i in range(len(w))]
            require(any(s),'strict')
            x=Fraction(Y)**m*Fraction(K)**sum(coeff)
            if min(s)>=0 and x>=(3*scale/2)**n:
                return True
            if max(s)<=0 and x<=(2*scale/3)**n:
                return True
        return False

    for u,v,_ in LIFTS:
        scale=Fraction(v**3,u**2)
        orders=set()
        twice=set()
        for r in DictReader(old.TABLE.read_text().splitlines()):
            if r['canonical_23']!='1':
                continue
            word=r['increasing_order']
            w=tuple(map(int,word))
            if outside(w,scale):
                continue
            if ways[r['list']]==2:
                twice.add(word)
                continue
            orders.add(word)
        if v==462:
            require(not twice and orders==common,'first lift')
            continue
        require(twice=={'623'} and common<orders and len(orders)==54,'second lift')
        more=orders-common
        for word in more:
            require(sum(e//2 for e in map(int,word) if e%2==0)==4,word)
        cap=3*scale*Y/2
        require(iroot(int(cap),16)==687640812237329,'smallest in x')
        require(iroot(int(cap/K**12),4)==2086391757902242,'largest in x')
        return ' '.join(sorted(more,key=lambda a:(len(a),a)))


def high_powers():
    # No prime bound is used. Every possible base is an integer >=2.
    require(Y%8==3 and Y%31 not in {pow(i,3,31) for i in range(31)},'square or cube')
    require(Y.bit_length()==773,'bit bound')
    for n in range(5,Y.bit_length()):
        g=iroot(Y,2*n)
        a,b=(g-100,g+100) if n==5 else (g,g+1)
        require(Y-a**(2*n)>10**96*a**n and b**(2*n)-Y>10**96*b**n,('cut',n))
        for i in range(a+1,b):
            require(Y%i,'possible divisor')
    require(all((m==n==3 or (m%2==n%2==0) or (3 in (m,n) and (m*n)%2==0))
                for m in (2,3,4) for n in (2,3,4)),'small exponents')


if __name__=='__main__':
    require(len(argv) in (1,5),'supply all four replays or none')
    lift()
    high_powers()
    old.arithmetic()
    old.check_scan(old.SCAN,old.CONTROL)
    require(old.TABLE.read_text().splitlines()==old.report(),'prior bounds and orders')
    coprime()
    core=core_orders()
    print('Canonical core orders remaining:',core)
    print('Additional orders for the second lift:',full_orders(set(core.split())))
    for i,path in enumerate(SCANS):
        require(read(path,i%2,i//2)==COUNTS[i//2],('counts',path))
    if len(argv)==5:
        for path,raw in zip(SCANS,argv[1:]):
            require(path.read_bytes()==Path(raw).read_bytes(),('replay mismatch',raw))
    print('Four replays matched' if len(argv)==5 else 'Archives only, replay both CRT splits separately')
    print('Full sum: zero, two or four pairs. All gaps exceed 10^104.')
    print('Core after removing powers of 2 and 3: all gaps exceed 10^101.')
    print('Reduced sum: all gaps exceed 10^96, including exponents >= 5.')
