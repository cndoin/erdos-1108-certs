"""Unrestricted higher terms for minima 2 and 4. Standard Python only."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, isqrt, prod


def require(ok, what):
    if not ok:
        raise ValueError(what)


def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))


def v2(x):
    return (x&-x).bit_length()-1


def terminals():
    f=2
    live=[2]
    for n in range(3,257):
        f*=n
        following=[]
        for x in live:
            e=v2(x)
            if e<v2(f):
                yield n,x,e
            else:
                following.extend((x,x+f))
        live=following
    require(f==factorial(256) and v2(f)==255 and not live,'all orders fixed')


def two():
    # A terminal at n fixes all bits from 2 through n-1. The sum of
    # cylinder weights verifies that no choice of these bits is lost.
    leaves=list(terminals())
    require(sum(Fraction(1,2**(n-3)) for n,x,e in leaves)==1,'coverage')
    orders={e for n,x,e in leaves}
    require(len(leaves)==9740 and orders==set(range(1,255))-{2,6,14,21},'orders')
    # Every order found occurs with the empty continuation.
    pairs=[(n,x,k) for n,x,e in leaves for k in range(9,e+1,2) if e%k==0 and not prime(k)]
    counts=[len(pairs)]
    for p in (3,5,7,11,13,17,19,23):
        require(prime(p),'odd prime')
        keep=[]
        for n,x,k in pairs:
            if k%p or x%p==0 or n<2*p:
                keep.append((n,x,k))
                continue
            # Use p^3 only if p^3 divides n!. We can use less precision
            # than available, and the choice here always suffices.
            mod=p**(3 if n>=3*p else 2)
            phi=mod-mod//p
            if pow(x,phi//gcd(k,phi),mod)==1:
                keep.append((n,x,k))
        pairs=keep
        counts.append(len(pairs))
    require(counts==[9240,2844,1458,717,452,98,77,5,0],counts)
    return counts


@lru_cache(maxsize=None)
def powers(k,mod):
    # All residues, including nonunits. No character criterion here.
    return {pow(a,k,mod) for a in range(mod)}


def alternative():
    # Track the possible first positions at which a prefix could
    # first have settled, using the residue modulo 2^255 and the odd moduli.
    # The actual traversal is depth first, branching only on unresolved bits.
    odd=[3,5,7,11,13,17,19,23]
    modulus=(1<<255)*prod(p**3 for p in odd)
    def visit(n,r):
        a=n-n.bit_count()
        if r%(1<<a):
            e=next(k for k in range(1,255) if r%(1<<(k+1)))
            for k in range(9,e+1,2):
                if e%k or prime(k):
                    continue
                for p in reversed(odd):
                    if k%p:
                        continue
                    m=gcd(p**3,factorial(n))
                    if m>1 and r%m not in powers(k,m):
                        break
                else:
                    raise ValueError(('composite not excluded',n,k))
            return Counter([e])
        require(n<256,'unresolved path')
        return visit(n+1,r)+visit(n+1,(r+factorial(n))%modulus)
    require(visit(3,2)==Counter(e for n,x,e in terminals()),'second traversal')


def four():
    # Beyond 8 all terms are multiples of 9!. Only 2 and 3 are needed
    # to restrict the exponent, followed by a cube test modulo 7.
    counts=Counter()
    for mask in range(1,32,2):
        x=sum(factorial(4+i) for i in range(5) if mask>>i&1)
        g=0
        for p in (2,3):
            z=x
            e=0
            while z%p==0:
                e+=1
                z//=p
            if factorial(9)%(p**(e+1))==0:
                g=gcd(g,e)
        require(x%7 in (2,3,4) and x%7 not in powers(3,7),'cube')
        counts[g]+=1
    require(counts=={1:11,2:4,6:1},counts)


if __name__=='__main__':
    four()
    print('Composite exponent pairs remaining:',two())
    alternative()
    print('Minimum 2 requires an odd prime exponent at most 251. Minimum 4 requires 2.')
