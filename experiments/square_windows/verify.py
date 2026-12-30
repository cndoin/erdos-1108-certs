"""Erdos 1108: squares with one additional index. No project files required.
Run with Python 3.11+, numpy, numba. No precomputed sieve input.
"""
from math import factorial, isqrt
import sys
import numpy as np
from numba import njit

N = 100_000_000
ROOTS = (0,1,3,5,11,12,27,29,71,72,213,215,603,635,1917,1183893)
SQUARES = tuple(x*x for x in ROOTS)

def require(ok, message):
    if not ok:
        raise ArithmeticError(message)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def low():
    # Every continuation at index >= n contributes 0 modulo each divisor of n!.
    tests={4:8,6:9,8:128,10:25,12:81,16:2048,18:729,25:625,27:2187,32:8192}
    qr={p:{i*i%p for i in range(p)} for p in range(3,1000,2) if prime(p)}
    live=[0]
    for n in range(1,33):
        f=factorial(n)
        if n in qr:
            R=qr[n]
            live=[a for a in live if a%n in R]
        if n in tests:
            m=tests[n]
            require(f%m==0,'bad modulus')
            R={i*i%m for i in range(m)}
            live=[a for a in live if a%m in R]
        live += [a+f for a in live]
    require(len(live)==4134180,'coverage at 32')
    squares=sorted(a for a in live if isqrt(a)**2==a)
    require(tuple(squares)==SQUARES,'low squares')
    for a in squares[1:]:
        z=a
        subset=[]
        for n in range(32,0,-1):
            if z>=factorial(n):
                z-=factorial(n)
                subset.append(n)
        require(z==0 and max(subset)<=15,'representation')
        print('square',isqrt(a),sorted(subset))
    keep=set(squares)
    live=[a for a in live if a not in keep]
    print('nonsquare prefixes',len(live),flush=True)
    checks=0
    largest=0
    for n in range(33,158):
        if n in qr:
            R=qr[n]
            live=[a for a in live if a%n in R]
            if not live:break
        # For each remaining nonsquare a, rule out a+n! even after
        # addition of a multiple of 1000!, using a nonresidue prime.
        checks+=len(live)
        f=factorial(n)
        targets=[(p,{(v-f)%p for v in residues}) for p,residues in qr.items() if p>n]
        for a in live:
            for p,good in targets:
                if a%p not in good:
                    if p>largest:largest=p
                    break
            else:raise ArithmeticError(('missing witness',n,a))
    require(not live and n==157 and checks==32535572,'nonsquare coverage')
    print('All nonsquares excluded by prime <=',n)
    print('Additional terms checked:',checks,'largest extra witness:',largest,flush=True)

@njit
def stage(active,limit,p,shifts,cut):
    bits=np.zeros((p+63)//64,np.uint64)
    one=np.uint64(1)
    r=0
    for a in range((p+1)//2):
        bits[r>>6]|=one<<np.uint64(r&63)
        r+=2*a+1
        if r>=p:r-=p
    rem=shifts%p
    w=(1<<56)//p
    x=1
    count=0
    for n in range(1,limit+1):
        z=x*n
        x=z-(((z>>24)*w)>>32)*p
        if x>=p:x-=p
        if x>=p:x-=p
        if x>=p or x<0:raise ValueError('reduction')
        mask=int(active[n])
        if mask==0:continue
        if n<=cut:continue
        for i in range(len(rem)):
            if mask & (1<<i):
                y=x+rem[i]
                if y>=p:y-=p
                if (bits[y>>6] & (one<<np.uint64(y&63)))==0:
                    mask^=1<<i
        active[n]=mask
        if mask:count+=1
    return count,x

def high():
    # Include shift zero to handle a missing low block.
    shifts=np.array(SQUARES,dtype=np.int64)
    require(len(shifts)==16 and max(SQUARES)<2**41,'shift sizes')
    active=np.full(N+1,65535,dtype=np.uint16)
    active[:16]=0
    used=0
    for p in range(N+1,N+1001):
        if not prime(p):continue
        used+=1
        count,x=stage(active,N,p,shifts,15)
        # Wilson's theorem checks the end of each factorial stream.
        for j in range(N+1,p):x=x*j%p
        require(x==p-1,'Wilson')
        print('sieve',used,p,count,flush=True)
        if count==0:break
        if count<=5:
            print('residual',[(int(n),[a for j,a in enumerate(SQUARES) if int(active[n])>>j&1]) for n in np.flatnonzero(active)])
    require(count==0 and not np.any(active),'remaining cases')
    print('All 16 shifts excluded for 16 <= n <=',N,'last prime',p)

def controls():
    # Every trial below includes both exact solutions and nonsolutions.
    # Check all masks against direct Euler tests on the first three primes.
    shifts=np.array(SQUARES,dtype=np.int64)
    a=np.full(501,65535,dtype=np.uint16)
    a[0]=0
    expected=[0]+[65535]*500
    for p in (100000007,100000037,100000039):
        require(prime(p),'control prime')
        count,x=stage(a,500,p,shifts,0)
        require(x==factorial(500)%p,'control factorial')
        for n in range(1,501):
            f=factorial(n)
            for j,v in enumerate(SQUARES):
                if pow(f+v,(p-1)//2,p)==p-1:expected[n]&=~(1<<j)
                if isqrt(f+v)**2==f+v:require(int(a[n])>>j&1,'lost square')
            require(int(a[n])==expected[n],'wrong mask')
        require(count==sum(bool(t) for t in expected),'wrong count')
    print('Controls passed.',flush=True)

if __name__=='__main__':
    require(len(sys.argv)<=2 and sys.argv[-1] in (sys.argv[0],'low','high','controls'),'usage: verify.py [low|high|controls]')
    mode=sys.argv[1] if len(sys.argv)==2 else 'all'
    if mode in ('high','controls','all'):controls()
    if mode in ('high','all'):high()
    if mode in ('low','all'):low()
    print('PASS',mode)
