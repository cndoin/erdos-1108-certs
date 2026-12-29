"""1+a!+b!+c!, 2<=a<=10^6 except 4,5,7. Unbounded b,c except (2,3).
Uses Python 3.11+, NumPy and Numba. No imported certificates.
"""
import numpy as np
import numba as nb
from numba import njit,prange
from math import isqrt
nb.set_num_threads(min(6,nb.get_num_threads()))
A=10**6
H=512
T=40
N=A+2*H

@njit
def power(x,e,p):
    v=1
    while e:
        if e%2:v=(v*x)%p
        x=(x*x)%p
        e//=2
    return v

@njit
def nonsquare(x,p):
    return power(x%p,(p-1)//2,p)==p-1

@njit(parallel=True)
def windows(pr):
    # W[k,j]=(p-1-j)! modulo p, p=pr[k]. Only j<p is used.
    W=np.zeros((len(pr),2*H),np.int32)
    for k in prange(len(pr)):
        p=pr[k]
        h=min(p-1,2*H-1)
        v=1
        for j in range(1,h+1):v=v*j%p
        v=power(v,p-2,p)
        if h%2==0:v=p-v
        W[k,h]=v
        for j in range(h,0,-1):
            v=v*(p-j)%p
            W[k,j-1]=v
    return W

@njit(parallel=True)
def tables(qs):
    fs=np.zeros((T,N+1),np.int32)
    qr=np.zeros((T,qs[-1]),np.uint8)
    for i in prange(T):
        p=qs[i]
        f=1
        for n in range(1,N+1):
            f=f*n%p
            fs[i,n]=f
        for j in range((p+1)//2):qr[i,(j*j)%p]=1
    return fs,qr

@njit(parallel=True)
def run(pr,W,fs,qr,qs):
    # Per-block counts, two maximal offsets, failures, then witness histogram.
    R=np.zeros((1000,8+T),np.int64)
    for z in prange(1000):
        lo=np.int64(z)*1000+1
        for a in range(lo,lo+1000):
            if a in (1,4,5,7):continue
            R[z,0]+=1
            for k in range(np.searchsorted(pr,a+1),np.searchsorted(pr,a+H+1)):
                p=pr[k]
                if nonsquare(1+W[k,p-1-a],p):break
            else:
                R[z,5]+=1
                continue
            R[z,3]=max(R[z,3],p-a)
            R[z,1]+=p-1-a
            for b in range(a+1,p):
                if a==2 and b==3:continue
                for l in range(np.searchsorted(pr,b+1),np.searchsorted(pr,b+H+1)):
                    q=pr[l]
                    if nonsquare(1+W[l,q-1-a]+W[l,q-1-b],q):break
                else:
                    R[z,6]+=1
                    continue
                R[z,4]=max(R[z,4],q-b)
                R[z,2]+=q-1-b
                for c in range(b+1,q):
                    for j in range(T):
                        r=(1+fs[j,a]+fs[j,b]+fs[j,c])%qs[j]
                        if not qr[j,r]:
                            R[z,8+j]+=1
                            break
                    else:R[z,7]+=1
    return R

def main():
    b=np.ones(N+3001,dtype=np.bool_)
    b[:2]=False
    for j in range(2,isqrt(N+3000)+1):
        if b[j]:b[j*j::j]=False
    pp=np.flatnonzero(b).astype(np.int64)
    pr=pp[pp<=N]
    qs=pp[pp>N][:T]
    if len(qs)!=T:raise ArithmeticError('primes')
    W=windows(pr)
    if not np.all(W[:,0]==pr-1):raise ArithmeticError('Wilson window')
    fs,qr=tables(qs)
    for j,p in enumerate(map(int,qs)):
        f=int(fs[j,N])
        for i in range(N+1,p):f=f*i%p
        if f!=p-1:raise ArithmeticError('global factorial')
    R=run(pr,W,fs,qr,qs)
    s=R.sum(axis=0)
    print('a count, b count (incl. 2,3), c count',*s[:3])
    print('max p-a, max q-b',*R[:,3:5].max(axis=0))
    print('missing witnesses',*s[5:8])
    if np.any(s[5:8]) or s[0]!=A-4 or s[2]!=sum(s[8:]):raise ArithmeticError('coverage')
    for p,n in zip(qs,s[8:]):
        if n:print('witness',p,n)
    print('PASS with the stated exceptions')
if __name__=='__main__':main()
