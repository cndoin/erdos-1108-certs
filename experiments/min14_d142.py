"""Unconditional d=142 witness, verifiable with Python's standard library.

A Lucas certificate proves each n prime via a unit of order n-1. For
every distinct prime q dividing n-1, the power at (n-1)/q must differ
from one. Complete prime factorizations of n-1 are checked recursively.
The existence of this order implies phi(n) >= n-1, so n must be prime.
This file requires no data files, imports from the project, or conjectures.
"""
from math import factorial, isqrt, prod

P = 7483347383785540447494971
UNIT = 5144147413066943686764097
INDICES = (14,17,24,142)
# n -> generator, prime-power decomposition of n-1
CERT = {
    P: (2, ((2,1),(5,1),(73,1),(36083,1),(284099459571161483,1))),
    36083: (2, ((2,1),(18041,1))),
    18041: (3, ((2,3),(5,1),(11,1),(41,1))),
    284099459571161483: (2, ((2,1),(73,1),(911,1),(12601,1),(169509547,1))),
    12601: (11, ((2,3),(3,2),(5,2),(7,1))),
    169509547: (2, ((2,1),(3,2),(131,1),(71887,1))),
    71887: (3, ((2,1),(3,1),(11981,1))),
    11981: (2, ((2,2),(5,1),(599,1))),
}


def require(ok, context):
    if not ok:
        raise ValueError(context)


def prove_prime(n):
    if n < 1000:
        require(n>=2 and all(n%i for i in range(2,isqrt(n)+1)), ('leaf',n))
        return
    require(n in CERT, ('missing node',n))
    g, factors = CERT[n]
    require(all(2<=q<n and e>=1 for q,e in factors), ('factor range',n))
    require(prod(q**e for q,e in factors)==n-1, ('factor product',n))
    require(pow(g,n-1,n)==1, ('power',n))
    for q,_ in factors:
        prove_prime(q)
        require(pow(g,(n-1)//q,n)!=1, ('order',n,q))


def verify(indices=INDICES, unit=UNIT):
    prove_prime(P)
    total = sum(factorial(i) for i in indices)
    t,r = divmod(total,P)
    require(r==0 and t%P==unit and 0<unit<P, 'valuation')
    # Independent recurrence, never constructing the large factorials.
    s=0
    for i in indices:
        v=1
        for j in range(2,i+1):
            v=(v*j)%(P*P)
        s=(s+v)%(P*P)
    require(s==P*unit, 'modular recurrence')
    return s


if __name__=='__main__':
    r=verify()
    print('Certified prime',P)
    print('S mod p^2 =',r)
    print('S/p mod p =',UNIT)
    print('v_p(S) = 1. Excluded',INDICES)
