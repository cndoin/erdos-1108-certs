"""Finite checks of identities used in the two least-index estimates.

These controls neither prove asymptotics nor assert an effective onset.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, prod
from collections import Counter

from minimum_windows import legendre, require


def log_bounds(base):
    # log b = 2 atanh((b-1)/(b+1)), bound the positive remainder.
    x=F(base-1,base+1)
    s=2*sum(x**i/i for i in range(1,40,2))
    return s,s+2*x**41/(41*(1-x*x))


def margins():
    for base,j,mult,target,loose in [(2,3,1,2109,1870),(3,4,2,1105,990)]:
        a,b=log_bounds(base)
        low,high=1/(2*b),1/(2*a)
        for B,t in [(F(3454,1000),target),(F(4),loose)]:
            require(2*low/(j+1)-mult*B*high**2/(j*(j+1))>F(t,10000),'density margin')
        for w in range(500):
            require(int(w>0)*j*(j+1)>=2*j*w-w*(w-1),'moment inequality')
    # Exponent inequalities in the growing-parameter proof.
    u=F(1,100)
    b=F(7,20)
    y=F(1,20)
    require(1-2*u-2*b>F(1,4)>F(24,100)>2*u,'Fourier')
    require(1-F(2,5)>F(1,2)>F(48,100)>F(2,5),'fixed exponent')
    require(4*y<F(1,4) and 4*u<y,'retained primes and matching')
    require(5+100*(2*u+F(1,4)-b)==-3,'large prime union')


def windows():
    count=0
    for p in (11,13,17,19,23,29,31,43,67,101,311,827,1139,1607):
        if any(p%i==0 for i in range(2,p)):
            continue
        for t in range(1,min(10,p)):
            for bits in product(range(2),repeat=t-1):
                D=1+sum(bits[j-1]*prod(i-t for i in range(1,j+1)) for j in range(1,t))
                require(D or t==2,'rational zero')
                for a in [2,3]:
                    m=a*p-t
                    q=1+sum(bits[j-1]*prod(m+i for i in range(1,j+1)) for j in range(1,t))
                    require((q-D)%p==0 and legendre(m,p)==a-1,'window')
                count+=1
        for h in range(2,min(9,p)):
            q=factorial(h-1)
            coeff=[(-1)**i*(q//factorial(i)) for i in range(h)]
            unit=(factorial(2*p-1)//p)%p
            for i,c in enumerate(coeff):
                require((q*(factorial(2*p-1-i)//p)-unit*c)%p==0,'reverse window')
            sums=Counter(sum(b*c for b,c in zip(bits,coeff))
                         for bits in product(range(2),repeat=h))
            require(max(sums.values())==2,'rational fibers')
            if len({v%p for v in sums})==len(sums):
                counts=Counter(sum(bits[i]*(factorial(2*p-1-i)//p) for i in range(h))%p
                               for bits in product(range(2),repeat=h))
                require(max(counts.values())<=2,'modular fibers')
    print('Checked forward words:',count)


def digits(n,p):
    s=0
    while n:
        n,d=divmod(n,p)
        s+=d
    return s


def shifts():
    for p,r in [(2,7),(3,5),(5,3),(7,3),(11,2)]:
        P=p**r
        for n in range(3*P):
            v=legendre(n,p)
            require((p-1)*v==n-digits(n,p),'Legendre')
            for h in (1,2,5,11):
                if n//P==(n+h)//P:
                    require(legendre(n+h,p)-v==legendre((n+h)%P,p)-legendre(n%P,p),'low digits')
            for ell in [2,3,5,13]:
                if v%ell==0:
                    require((n-digits(n,p))%(ell*(p-1))==0,'joint modulus')
        for ell in [2,3,5]:
            for a in range(1,ell):
                for b in range(P):
                    # DFT phase distribution via the digits vs direct summation.
                    M=ell*P
                    direct=Counter((P*a*legendre(x,p)-ell*b*x)%M for x in range(P))
                    via_digits=Counter({0:1})
                    for j in range(r):
                        delta=P*a*((p**j-1)//(p-1))-ell*b*p**j
                        updated=Counter()
                        for d in range(p):
                            for x,c in via_digits.items():
                                updated[(x+d*delta)%M]+=c
                        via_digits=updated
                    require(direct==via_digits,'digit Fourier identity')


if __name__=='__main__':
    margins()
    windows()
    shifts()
    print('Integer and rational controls passed')
