"""Exact finite event and conditioning checks for JOINT_SIEVE.md."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, isqrt


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def law(n,k,p):
    if k<0 or k>n:
        return Q(0)
    return comb(n,k)*p**k*(1-p)**(n-k)


def density():
    cases=0
    for n in range(2,24):
        for r in range(1,n):
            p=Q(r,n)
            norm=law(n,r,p)
            for t in range(n+1):
                total=0
                for j in range(t+1):
                    # A specified t-bit word, then aggregate all equal-count words.
                    mult=law(n-t,r-j,p)/norm
                    word=p**j*(1-p)**(t-j)*mult
                    target=Q(comb(n-t,r-j),comb(n,r)) if 0<=r-j<=n-t else Q(0)
                    require(word==target,'conditioning')
                    total+=comb(t,j)*word
                    cases+=1
                require(total==1,'normalization')
    print('Exact cylinder multipliers:',cases)


def events():
    checked=0
    for n,t,m in ((10,5,2),(13,7,3),(16,8,4)):
        z=4*n
        primes=[p for p in range(2,z+1) if all(p%q for q in range(2,isqrt(p)+1))]
        def simple(x,p):
            return x%p==0 and x%(p*p)!=0
        vals=[0]
        for i in range(1,n+1):
            vals+=[x+factorial(i) for x in vals]
        totals=Counter()
        for mask,x in enumerate(vals):
            r=mask.bit_count()
            a=not any(simple(x,p) for p in primes if 2*p<t)
            b=not any(simple(x,p) for p in primes if p>n)
            g=not any(simple(x,p) for p in primes)
            mid=any(x%p==0 for p in primes if 2*p>=t and p<=n-m)
            end=any(x%p==0 for p in primes if n-m<p<=n)
            low=vals[mask%2**(n-m)]
            require(a==(not any(simple(low,p) for p in primes if 2*p<t)),'initial range')
            require(mid==any(low%p==0 for p in primes if 2*p>=t and p<=n-m),'middle range')
            require(g<=a*b and a*b-g<=a*b*mid+a*end,'event sandwich')
            totals[r,'g']+=g
            totals[r,'ab']+=a*b
            totals[r,'all']+=1
            checked+=1
        for r in range(n+1):
            require(totals[r,'all']==comb(n,r),'size')
        print(n,'words, initial and upper tests, all tests:',2**n,
              sum(totals[r,'ab'] for r in range(n+1)),sum(totals[r,'g'] for r in range(n+1)))
    return checked


if __name__=='__main__':
    density()
    print('PASS, words:',events())
