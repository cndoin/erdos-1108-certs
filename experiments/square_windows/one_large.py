"""Exhaust 1+a!+b!+c!, 2<=a<=10^8 except 4,5,7 and (a,b)=(2,3).

Run python -B one_large.py > one_large.csv.  --bands 4 is a smoke test.
Each complete row certifies a disjoint band of a; b,c have no upper limit.
Requires 64-bit Python, NumPy and Numba. No file input.
"""
import argparse
from math import isqrt
import numpy as np
import numba as nb
from numba import njit, prange
nb.set_num_threads(min(8, nb.get_num_threads()))

A = 100_000_000
B = 250_000
H = 1024
T = 48
N = A + 2*H

@njit
def power(x,e,p):
    v=1
    while e:
        if e%2:v=v*x%p
        x=x*x%p
        e//=2
    return v

@njit(parallel=True)
def windows(pr):
    # W[k,j] = (p-1-j)! mod p by Wilson, only j<p is used.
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
    for k in prange(T):
        p=qs[k]
        f=init[k]
        fs[k,0]=f
        for i in range(1,B+2*H+1):
            f=f*(base+i)%p
            fs[k,i]=f
            if i==B:init[k]=f

@njit(parallel=True)
def run(base,pr,W,fs,qr,qs):
    # a, b, c counts; two maxima; three failure counters; histogram.
    R=np.zeros((B//500,8+T),np.int64)
    for z in prange(B//500):
        lo=base+np.int64(z)*500+1
        for a in range(lo,lo+500):
            if a in (1,4,5,7):continue
            R[z,0]+=1
            for k in range(np.searchsorted(pr,a+1),np.searchsorted(pr,a+H+1)):
                p=pr[k]
                if power((1+W[k,p-1-a])%p,(p-1)//2,p)==p-1:break
            else:
                R[z,5]+=1
                continue
            R[z,3]=max(R[z,3],p-a)
            R[z,1]+=p-1-a
            for b in range(a+1,p):
                if a==2 and b==3:continue
                for l in range(np.searchsorted(pr,b+1),np.searchsorted(pr,b+H+1)):
                    q=pr[l]
                    x=1+W[l,q-1-a]+W[l,q-1-b]
                    if power(x%q,(q-1)//2,q)==q-1:break
                else:
                    R[z,6]+=1
                    continue
                R[z,4]=max(R[z,4],q-b)
                R[z,2]+=q-1-b
                for c in range(b+1,q):
                    for j in range(T):
                        r=1+fs[j,a-base]+fs[j,b-base]+fs[j,c-base]
                        t=qs[j]
                        if r>=t:r-=t
                        if r>=t:r-=t
                        if not ((qr[j,r>>6]>>np.uint64(r&63))&np.uint64(1)):
                            R[z,8+j]+=1
                            break
                    else:R[z,7]+=1
    return R

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bands',type=int,default=A//B)
    bands=parser.parse_args().bands
    if not 1<=bands<=A//B or B%500 or A%B:raise ValueError('band size')
    sieve=np.ones(N+4001,dtype=np.bool_)
    sieve[:2]=False
    for j in range(2,isqrt(N+4000)+1):
        if sieve[j]:sieve[j*j::j]=False
    pp=np.flatnonzero(sieve).astype(np.int64)
    qs=pp[pp>N][:T].copy()
    del sieve
    if len(qs)!=T:raise ArithmeticError('witness primes')
    for p in map(int,qs):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):raise ArithmeticError('composite')
    print('lo,hi,a,b,c,max_p_a,max_q_b,'+','.join(map(str,qs)),flush=True)
    qr=np.zeros((T,(int(qs[-1])+63)//64),np.uint64)
    maketable(qr,qs)
    fs=np.empty((T,B+2*H+1),np.int32)
    init=np.ones(T,np.int64)
    totals=np.zeros(3,np.int64)
    for base in range(0,bands*B,B):
        pr=pp[np.searchsorted(pp,base+2):np.searchsorted(pp,base+B+2*H+1)]
        W=windows(pr)
        if not np.all(W[:,0]==pr-1):raise ArithmeticError('Wilson window')
        factorials(fs,qs,base,init)
        R=run(base,pr,W,fs,qr,qs)
        s=R.sum(axis=0)
        if np.any(s[5:8]) or s[0]!=B-4*(base==0) or s[2]!=sum(s[8:]):
            raise ArithmeticError(('coverage',base,s[:8]))
        totals+=s[:3]
        if base+B==10**6 and tuple(totals)!=(999996,23539517,523644793):
            raise ArithmeticError('million comparison')
        if base+B==A:
            for p,x in zip(map(int,qs),map(int,init)):
                for i in range(A+1,p):x=x*i%p
                if x!=p-1:raise ArithmeticError('global factorial')
        print(base+1,base+B,*s[:3],*R[:,3:5].max(axis=0),*s[8:],sep=',',flush=True)
        del W

if __name__=='__main__':main()
