"""Independent minimum-index sieve for squares. Positive indices, any length.
NumPy and Numba. Python integers close the residual prefixes.
"""
from math import factorial, isqrt
from collections import Counter
import numpy as np
import numba as nb
from numba import njit, prange

nb.set_num_threads(min(6,nb.get_num_threads()))
LIMIT=10**8
LAST=10
BLOCK=1000000

def require(ok,why):
    if not ok:raise ArithmeticError(why)

def prime_factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=1
    if n>1:yield n

def forbidden():
    # A marked prime might divide a normalized prefix. Never discard on it.
    table=np.zeros((LAST+1,3*factorial(LAST-1)+1),np.bool_)
    for t in range(1,LAST+1):
        if t==2:continue
        vals=[1]
        w=1
        for j in range(1,t):
            w*=j-t
            vals += [v+w for v in vals]
        require(len(vals)==2**(t-1) and 0 not in vals,('words',t))
        for v in vals:
            for p in prime_factors(abs(v)):table[t,p]=True
    return table

@njit
def divisors(n):
    # Each nonzero entry is a prime divisor, not necessarily the smallest.
    sp=np.zeros(n+1,np.int32)
    p=2
    while p*p<=n:
        if not sp[p]:
            for i in range(p*p,n+1,p):sp[i]=p
        p+=1
    return sp

@njit(parallel=True)
def sweep(sp,table,limit):
    fail=np.zeros(limit+1,np.uint8)
    for i in prange(1,limit+1):
        m=np.int64(i)
        for t in range(1,LAST+1):
            if t==2:continue
            n=m+t
            while n>1:
                p=np.int64(sp[n])
                if p==0:p=n
                if p<=m and (p>=table.shape[1] or not table[t,p]):
                    u=m
                    e=0
                    while u:
                        u//=p
                        e+=u
                    if e%2:
                        fail[m]=t
                        break
                while n%p==0:n//=p
            if fail[m]:break
    return fail

def order(x,p):
    e=0
    while x%p==0:
        x//=p
        e+=1
    return e

def legendre(x,p):
    s=0
    while x:
        x//=p
        s+=x
    return s

def close(m):
    opts=[1]
    prod=1
    powers={}
    for t in range(1,29):
        prod*=m+t
        for p in prime_factors(m+t):
            powers[p]=(order(prod,p),legendre(m,p))
        keep=[]
        for a in opts:
            for p,(s,e) in powers.items():
                f=order(a,p)
                if f<s and (e+f)%2:break
                if m<=20 and f<s:
                    b=factorial(m)*a//p**(e+f)
                    mod=p if p!=2 else 2**min(3,s-f)
                    if b%mod not in {x*x%mod for x in range(mod)}:break
            else:keep.append(a)
        if not keep:return t
        opts=keep+[a+prod for a in keep]
    raise ArithmeticError(('unclosed',m))

def main():
    table=forbidden()
    sp=divisors(LIMIT+LAST)
    fail=sweep(sp,table,LIMIT)
    require(not fail[1] and not fail[4],'positive controls')
    print('lo,hi,odd_order,remaining,deepest',flush=True)
    total=0
    for b in range(0,LIMIT,BLOCK):
        extra=np.flatnonzero(fail[b+1:b+BLOCK+1]==0)+b+1
        depths=Counter(close(int(m)) for m in extra if m!=1 and m!=4)
        require(sum(depths.values())==len(extra)-(2 if b==0 else 0),'exception count')
        print(b+1,b+BLOCK,BLOCK-len(extra),len(extra),max(depths,default=0),sep=',',flush=True)
        total+=sum(depths.values())
    require(total==int((fail[1:]==0).sum())-2,'global coverage')
    require(1==1**2 and factorial(4)+factorial(5)==12**2,'representatives')
if __name__=='__main__':main()
