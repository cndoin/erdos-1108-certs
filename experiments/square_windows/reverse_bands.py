"""Second enumeration of the one_large.csv ranges, regrouped by b.

Uses distinct final primes, tabled inverse recurrences, Jacobi tests and
a reverse c loop. Each band is checked against the first scan, including
the number of triples. No mask or decision is imported from that scan.
"""
from pathlib import Path
from math import isqrt
import argparse
import csv
import numpy as np
import numba as nb
from numba import njit, prange

nb.set_num_threads(min(8,nb.get_num_threads()))
STEP=250000
HALO=1024
W=48
LIMIT=100_000_000

def require(v,msg):
    if not v:
        raise ArithmeticError(msg)

def primes(limit):
    # Odd entries only, index i represents 2*i+1.
    s=bytearray([1])*((limit+1)//2)
    s[0]=0
    for p in range(3,isqrt(limit)+1,2):
        if s[p//2]:
            start=p*p//2
            s[start::p]=bytes((len(s)-1-start)//p+1)
    return 2*np.flatnonzero(np.frombuffer(s,dtype=np.uint8)).astype(np.int64)+1

@njit
def jacobi(x,p):
    x%=p
    sign=1
    while x:
        while x%2==0:
            x//=2
            if p%8==3 or p%8==5:sign=-sign
        if x%4==3 and p%4==3:sign=-sign
        p,x=x,p%x
    return sign if p==1 else 0

@njit(parallel=True)
def near(pr):
    # t[p,j] = (p-1-j)! = -t[p,j-1]/j modulo p.
    table=np.zeros((len(pr),2*HALO),np.int32)
    for i in prange(len(pr)):
        p=pr[i]
        inv=np.zeros(2*HALO,np.int64)
        inv[1]=1
        table[i,0]=p-1
        for j in range(1,min(p,2*HALO)):
            if j>1:inv[j]=p-((p//j)*inv[p%j])%p
            table[i,j]=p-(table[i,j-1]*inv[j])%p
    return table

@njit
def group(base,pr,tab):
    # The record for b contains each a for which a < b < p(a).
    gap=np.zeros(STEP+1,np.int32)
    counts=np.zeros(STEP+HALO+2,np.int64)
    maxgap=0
    k=len(pr)-1
    for i in range(STEP,0,-1):
        a=base+i
        if a in (1,4,5,7):continue
        while k>0 and pr[k-1]>a:k-=1
        l=k
        while l<len(pr) and pr[l]<=a+HALO:
            p=pr[l]
            if jacobi(tab[l,p-1-a]+1,p)<0:
                gap[i]=p-a
                maxgap=max(maxgap,p-a)
                counts[i+1]+=1
                counts[i+p-a]-=1
                break
            l+=1
        if not gap[i]:raise ArithmeticError('first cutoff')
    extent=0
    start=np.zeros_like(counts)
    for j in range(len(counts)-1):
        extent+=counts[j]
        start[j+1]=start[j]+extent
    src=np.empty(start[-1],np.int32)
    ptr=start.copy()
    for i in range(1,STEP+1):
        for j in range(i+1,i+gap[i]):
            src[ptr[j]]=i
            ptr[j]+=1
    for j in range(len(start)-1):
        if ptr[j]!=start[j+1]:raise ArithmeticError('adjacency')
    return start,src,maxgap

@njit(parallel=True)
def make_masks(qs):
    # Bit order deliberately different from the original.
    masks=np.zeros((W,1+(qs[-1]//32)),np.uint32)
    for k in prange(W):
        p=qs[k]
        for j in range((p+1)//2):
            x=j*j%p
            masks[k,x//32]|=np.uint32(1)<<np.uint32(31-x%32)
    return masks

@njit(parallel=True)
def fill(qs,f,base,state):
    for k in prange(W):
        q=qs[k]
        v=state[k]
        for j in range(1,STEP+2*HALO+1):
            v=(base+j)*v%q
            f[j,k]=v
        state[k]=f[STEP,k]

@njit(parallel=True)
def scan(base,pr,tab,start,src,qs,masks,f):
    # q-b max, processed pairs, unresolved leaves, missing c cutoff,
    # finite triple count and histogram. Tasks own disjoint b-ranges.
    report=np.zeros((512,5+W),np.int64)
    for h in prange(512):
        lo=1+np.int64(h)*512
        hi=min(lo+512,STEP+HALO+1)
        for j in range(lo,hi):
            b=base+j
            k=np.searchsorted(pr,b+1)
            for pos in range(start[j],start[j+1]):
                i=np.int64(src[pos])
                a=base+i
                if a==2 and b==3:continue
                l=k
                while l<len(pr) and pr[l]<=b+HALO:
                    q=pr[l]
                    if jacobi(1+tab[l,q-a-1]+tab[l,q-b-1],q)<0:break
                    l+=1
                if l==len(pr) or pr[l]>b+HALO:
                    report[h,3]+=1
                    continue
                q=pr[l]
                report[h,0]=max(report[h,0],q-b)
                report[h,1]+=1
                report[h,4]+=q-1-b
                for t in range(q-base-1,j,-1):
                    for s in range(W):
                        x=(1+f[i,s]+f[j,s]+f[t,s])%qs[s]
                        if not (masks[s,x//32] & (np.uint32(1)<<np.uint32(31-x%32))):
                            report[h,5+s]+=1
                            break
                    else:report[h,2]+=1
    return report

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bands',type=int,default=400)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    require(1<=args.bands<=400,'bands')
    with Path(__file__).with_name('one_large.csv').open(encoding='utf-8-sig') as inp:
        header,*archive=csv.reader(inp)
    require(len(archive)==400,'ledger')
    pp=primes(LIMIT+10000)
    qs=pp[pp>LIMIT+5000][:W].copy()
    require(len(qs)==W and not set(map(int,header[7:])).intersection(qs),'disjoint primes')
    for p in map(int,qs):
        require(all(p%d for d in range(2,isqrt(p)+1)),'final prime')
    for p in map(int,pp[:80]):
        residues={j*j%p for j in range(p)}
        for x in range(2*p):
            require((jacobi(x,p)<0)==(x%p not in residues),'Jacobi control')
    masks=make_masks(qs)
    f=np.zeros((STEP+2*HALO+1,W),np.int32)
    state=np.ones(W,np.int64)
    with args.output.open('x',encoding='ascii',newline='') as out:
        writer=csv.writer(out,lineterminator='\n')
        writer.writerow(['lo','hi','a','b','c','max_p_a','max_q_b',*qs])
        for block in range(args.bands):
            base=block*STEP
            pr=pp[pp.searchsorted(base+2):pp.searchsorted(base+STEP+2*HALO+1)]
            tab=near(pr)
            start,src,gap=group(base,pr,tab)
            fill(qs,f,base,state)
            report=scan(base,pr,tab,start,src,qs,masks,f)
            total=report.sum(axis=0)
            require(total[2]==total[3]==0,('missing witness',block))
            require(total[1]==len(src)-(base==0) and total[4]==sum(total[5:]),'internal counts')
            row=[base+1,base+STEP,STEP-4*(base==0),len(src),total[4],gap,report[:,0].max()]
            require(row==list(map(int,archive[block][:7])),('different counts',block,row))
            if base+STEP==LIMIT:
                for x,p in zip(map(int,state),map(int,qs)):
                    for j in range(LIMIT+1,p):x=x*j%p
                    require(x==p-1,'Wilson')
            writer.writerow([*row,*total[5:]])
            out.flush()
            del tab,src
            if block%20==19:print('checked',base+STEP,flush=True)
    print('PASS',args.bands,'bands')
if __name__=='__main__':main()
