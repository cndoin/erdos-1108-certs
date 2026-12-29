"""Four factorial squares, 144+c!+d!, 6 <= c <= 10^6 and c < d.
No external tables. Python 3.11+, numpy, numba.
"""
from math import isqrt
import numpy as np
from numba import njit

C=10**6
H=2048

def primes(m):
    b=bytearray([1])*(m+1)
    b[0:2]=bytes(2)
    for p in range(2,isqrt(m)+1):
        if b[p]:
            b[p*p::p]=bytes((m-p*p)//p+1)
    return np.array([i for i,t in enumerate(b) if t],dtype=np.int64)

@njit
def modpow(x,e,p):
    a=1
    while e:
        if e&1:a=a*x%p
        x=x*x%p
        e>>=1
    return a

@njit
def bounds(C,H,pr):
    hi=np.zeros(C+1,np.int64)
    for p in pr:
        if p<7:continue
        if p>C+H:break
        # Wilson at c=p-1-j, v=(-1)^(j+1) j! = (c!)^-1 mod p.
        v=p-1
        for c in range(p-1,max(5,p-H-1),-1):
            if c<=C and c!=7 and not hi[c]:
                # Multiply 144+c! by v^2 before Euler's test.
                a=((144*v+1)%p)*v%p
                if modpow(a,(p-1)//2,p)==p-1:hi[c]=p
            v=v*c%p
    return hi

@njit
def pairs(C,hi,pr):
    tot=0
    for c in range(6,C+1):
        if c==7:continue
        if hi[c]<=c:raise ValueError('uncovered index')
        tot+=hi[c]-1-c
    # The d-c differences are each below H. Retain no per-pair
    # mutable flags: scan every index and stop at its first witness.
    upper=np.max(hi)
    fs=np.empty((upper+1,len(pr)),np.int32)
    qr=np.zeros((len(pr),pr[-1]),np.uint8)
    for j,p in enumerate(pr):
        if p<=upper:raise ValueError('prime too small')
        f=1
        for n in range(1,upper+1):
            f=f*n%p
            fs[n,j]=f
        for i in range((p+1)//2):qr[j,(i*i)%p]=1
    hist=np.zeros(len(pr),np.int64)
    for c in range(6,C+1):
        if c==7:continue
        for d in range(c+1,hi[c]):
            for j in range(len(pr)):
                r=144+fs[c,j]+fs[d,j]
                if not qr[j,r%pr[j]]:
                    hist[j]+=1
                    break
            else:raise ArithmeticError('pair missing witness')
    if np.sum(hist)!=tot:raise ArithmeticError('count')
    return tot,hist

def main():
    pr=primes(C+H+3000)
    hi=bounds(C,H,pr)
    if tuple(np.flatnonzero(hi==0))!=tuple(range(6))+(7,):
        raise ArithmeticError('unexpected prefix')
    # Independent direct factorial congruences at every selected prime,
    # using Wilson in the form c! * j! = (-1)^(j+1) mod p.
    for c in range(6,C+1):
        if c==7:continue
        p=int(hi[c])
        j=p-1-c
        if not 0<=j<H:raise ArithmeticError(c)
        a=1
        for i in range(2,j+1):a=a*i%p
        r=(144+(-1 if j%2==0 else 1)*pow(a,-1,p))%p
        if pow(r,(p-1)//2,p)!=p-1:raise ArithmeticError(c)
    print('largest prime bound',max(hi),'max p-c',max(hi-np.arange(C+1)),flush=True)
    witnesses=pr[pr>C+H][:40]
    if len(witnesses)!=40:raise ArithmeticError('prime list')
    tot,hist=pairs(C,hi,witnesses)
    print('pairs',tot)
    for p,t in zip(witnesses,hist):
        if t:print('witness',p,t)
    print('PASS. Only c=7 requires a separate tail test.')
if __name__=='__main__':main()
