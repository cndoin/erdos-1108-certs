"""Independent replay of the 16-shift range with Wilson complements.
Uses ordinary remainder and a byte per residue. No imports from verify.py.
"""
from math import isqrt
import numpy as np
from numba import njit

@njit
def reverse(p,s,mask,N):
    square=np.zeros(p,np.uint8)
    for k in range((p+1)//2):
        square[(k*k)%p]=1
    # v = 1/N! mod p by Wilson. All primes are > N.
    v=p-1
    for i in range(N+1,p):
        v=v*i%p
    a=s%p
    remaining=0
    for n in range(N,15,-1):
        flags=int(mask[n])
        if flags:
            b=square[v]
            for j in range(16):
                if flags & (1<<j):
                    w=(1+a[j]*v)%p
                    # n! + a = (1+a*v)/v, allowing zero
                    if w and square[w]!=b:
                        flags -= 1<<j
            mask[n]=flags
            if flags:remaining+=1
        v=v*n%p
    for n in range(15,0,-1):v=v*n%p
    if v!=1: raise ArithmeticError('reverse stream')
    return remaining

def main():
    f=1
    vals=[0]
    for i in range(1,16):
        f*=i
        vals.extend([x+f for x in vals])
    s=np.array(sorted(x for x in vals if isqrt(x)**2==x),dtype=np.int64)
    if len(s)!=16:raise ArithmeticError('prefix')
    N=10**8
    mask=np.full(N+1,0xffff,np.uint16)
    mask[:16]=0
    for p in range(N+609,N,-2):
        if any(p%t==0 for t in range(3,isqrt(p)+1,2)):continue
        left=reverse(p,s,mask,N)
        print(p,left,flush=True)
        if not left:break
    if np.any(mask):raise ArithmeticError('unresolved')
    print('PASS reverse')
if __name__=='__main__':main()
