"""Check every residual leaf by fixed-depth enumeration and digit sums."""
from csv import DictReader
from functools import lru_cache
from math import factorial, gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from minimum_windows import ROOT, FILES, close, require, verify


@lru_cache(maxsize=None)
def primes_through(bound):
    flags=bytearray(b'\x01')*(bound+1)
    ps=[]
    for p in range(2,bound+1):
        if flags[p]:
            ps.append(p)
            for k in range(p*p,bound+1,p):
                flags[k]=0
    return ps


def divisors(n):
    for p in primes_through(32000):
        if p*p>n:
            break
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
    if n>1:
        yield n


def digit_order(n,p):
    x=n
    while x:
        x,d=divmod(x,p)
        n-=d
    require(n%(p-1)==0,'digit formula')
    return n//(p-1)


def leaves(m,h):
    # Examine all 2^(h-1) leaves, including those pruned earlier by close.
    terms=[prod(range(m+1,m+1+i)) for i in range(h)]
    r=terms[-1]*(m+h)
    ps={p for z in range(m+1,m+h+1) for p in divisors(z)}
    orders={p:digit_order(m,p) for p in ps}
    for mask in range(1,1<<h,2):
        q=sum(x for i,x in enumerate(terms) if mask>>i&1)
        # p divides the reduced denominator iff v_p(q) < v_p(r).
        den=r//gcd(r,q)
        fixed={}
        for p in ps:
            if den%p:
                continue
            z=q
            e=orders[p]
            while z%p==0:
                z//=p
                e+=1
            fixed[p]=e
        g=gcd(*fixed.values())
        if g==1:
            continue
        require(m<=24 and g>=2,('gcd',m,mask,g))
        s=factorial(m)*q
        for k in divisors(g):
            # Test all residues directly instead of using Euler's criterion.
            require(any((s//p**e)%p not in {pow(i,k,p) for i in range(1,p)}
                        for p,e in fixed.items()),('residue',m,mask,k))
    return 1<<(h-1)


def minimum14():
    small=[]
    for mask in range(1,1<<12,2):
        indices=tuple(i+14 for i in range(12) if mask>>i&1)
        if sum(map(factorial,indices))%(11**2*13**2)==0:
            small.append(indices)
    require(len(small)==20 and {v for v in small if len(v)<=4}==
            {(14,17,24),(14,19,23,24)},'first twelve digits')
    for v,p,c in [((14,17,24),283,100),((14,19,23,24),79,26)]:
        require(p in primes_through(300) and sum(map(factorial,v))%(p*p)==p*c,'prefix')
    require(legendre_pair()==(5,2),'minimum 14 exponents')


def legendre_pair():
    return tuple(digit_order(14,p) for p in (3,5))


def test():
    minimum14()
    paths=[ROOT/f for f in FILES]
    with paths[1].open() as f:
        ms=[int(row['minimum']) for row in DictReader(f)]
    require(len(ms)==1614 and {1,2,4}<=set(ms),'residual count')
    total=0
    for m in ms:
        if m not in (1,2,4):
            total+=leaves(m,close(m,15))
    print('Direct fixed-depth leaves checked:',total)
    for m in (1,2,4):
        try:
            close(m,8)
        except ValueError as err:
            require(err.args[0][0]=='inconclusive','positive control')
        else:
            raise ValueError(('removed a solution',m))
    with TemporaryDirectory() as root:
        for i,path in enumerate(paths):
            bad=Path(root)/path.name
            lines=path.read_text().splitlines()
            for test_data in (lines[:-1], [lines[0],lines[2],*lines[2:]]):
                bad.write_text('\n'.join(test_data)+'\n')
                altered=paths.copy()
                altered[i]=bad
                try:
                    verify(altered)
                except ValueError:
                    continue
                raise ValueError('damaged file accepted')
    print('Positive controls and damaged archives checked')


if __name__=='__main__':
    test()
