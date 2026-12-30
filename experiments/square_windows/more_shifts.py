"""Additional shifts A+c!+d!, 16 <= c <= 10^8, d>c.
Run with 64-bit Python 3.11+, NumPy and Numba. Memory approx. 1.2 GB.
No cache or archive inputs. See proof.md. No assertions disabled by -O.
"""
from math import isqrt
import numpy as np
import numba as nb
from numba import njit, prange
nb.set_num_threads(min(nb.get_num_threads(),6))
C=100_000_000
H=1024
B=250_000
T=40

def primes(m):
    b=np.ones(m+1,dtype=np.bool_)
    b[:2]=False
    for p in range(2,isqrt(m)+1):
        if b[p]:
            b[p*p::p]=False
    return np.flatnonzero(b).astype(np.int64)

@njit
def euler(x,p):
    a=1
    e=(p-1)//2
    while e:
        if e&1:a=a*x%p
        x=x*x%p
        e>>=1
    return a

@njit(parallel=True)
def bounds(pr,delta,A):
    # Disjoint intervals [lo,hi) of c. For each c keep its first witness.
    for block in prange(C//B):
        lo=max(16,np.int64(block)*B+1)
        hi=(np.int64(block)+1)*B+1
        first=lo
        for i in range(np.searchsorted(pr,lo+1),np.searchsorted(pr,hi+H)):
            p=pr[i]
            v=p-1
            for c in range(p-1,max(first-1,p-H-1),-1):
                if c<hi and not delta[c]:
                    a=((A*v+1)%p)*v%p
                    if euler(a,p)==p-1:delta[c]=p-c
                v=v*c%p
            while first<hi and delta[first]:first+=1
            if first==hi:break

@njit(parallel=True)
def maketable(qr,qs):
    for i in prange(T):
        p=qs[i]
        x=0
        for j in range((p+1)//2):
            qr[i,x>>6] |= np.uint64(1)<<np.uint64(x&63)
            x+=2*j+1
            if x>=p:x-=p

@njit(parallel=True)
def factorials(fs,qs,base,init):
    # init[k] starts at base! mod qs[k].
    for k in prange(T):
        p=qs[k]
        f=init[k]
        fs[k,0]=f
        for i in range(1,B+H+1):
            f=f*(base+i)%p
            fs[k,i]=f
            if i==B:init[k]=f

@njit(parallel=True)
def exhaust(fs,qs,qr,base,delta,A):
    # Independent row per chunk, including diagnostics.
    stats=np.zeros((250,T+3),np.int64)
    for z in prange(250):
        for i in range(1+np.int64(z)*1000,1+(np.int64(z)+1)*1000):
            c=base+i
            if c<16:continue
            for j in range(i+1,i+delta[c]):
                for k in range(T):
                    r=A+np.int64(fs[k,i])+np.int64(fs[k,j])
                    p=qs[k]
                    if r>=p:r-=p
                    if r>=p:r-=p
                    if not ((qr[k,r>>6]>>np.uint64(r&63))&np.uint64(1)):
                        stats[z,k]+=1
                        break
                else:
                    stats[z,T]+=1
                    stats[z,T+1]=c
                    stats[z,T+2]=base+j
    return stats

def main():
    if B!=250000 or C%B or H>=32767:raise ValueError('constants')
    pr=primes(C+H+3000)
    shifts=(1,25,121,5041)
    gaps=[]
    counts=[]
    for A in shifts:
        delta=np.zeros(C+1,np.int16)
        bounds(pr,delta,A)
        if list(np.flatnonzero(delta==0))!=list(range(16)) or not 0<delta.max()<=H:
            raise ArithmeticError(('missing cutoff',A))
        total=int(delta.sum(dtype=np.int64))-(C-15)
        print('A',A,'largest offset',delta.max(),'at',delta.argmax(),'pairs',total,flush=True)
        gaps.append(delta)
        counts.append(total)
    qs=pr[pr>C][:T].copy()
    if len(qs)!=T or qs[-1]>C+H:raise ArithmeticError('witness primes')
    for p in map(int,qs):
        if any(p%t==0 for t in range(2,isqrt(p)+1)):raise ArithmeticError('composite')
    qr=np.zeros((T,(int(qs[-1])+63)//64),np.uint64)
    maketable(qr,qs)
    print('Tables ready',flush=True)
    fs=np.empty((T,B+H+1),np.int32)
    init=np.ones(T,np.int64)
    hist=np.zeros((len(shifts),T),np.int64)
    for base in range(0,C,B):
        factorials(fs,qs,base,init)
        for t,A in enumerate(shifts):
            s=exhaust(fs,qs,qr,base,gaps[t],A)
            if np.any(s[:,T]):raise ArithmeticError(('unresolved',A,s[s[:,T]>0,T:]))
            hist[t]+=s[:,:T].sum(axis=0)
        if (base+B)%5000000==0:print(base+B,int(hist.sum()),flush=True)
    for p,x in zip(map(int,qs),map(int,init)):
        for i in range(C+1,p):x=x*i%p
        if x!=p-1:raise ArithmeticError('Wilson')
    if list(hist.sum(axis=1))!=counts:raise ArithmeticError('pair coverage')
    for p,nn in zip(qs,hist.T):
        if any(nn):print('witness',p,*nn)
    print('PASS',shifts,counts)
if __name__=='__main__':main()
