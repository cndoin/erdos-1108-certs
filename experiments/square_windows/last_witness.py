"""Locate the last witness in the ledger and check every prime by direct
forward recurrence and Euler's criterion, independent of the square table.
"""
import csv
from pathlib import Path
from one_large import np, njit, prange, isqrt, T, H, B, N, windows, maketable, factorials, power

@njit(parallel=True)
def start(qs,base):
    # Wilson to obtain base! by working from the far end.
    out=np.ones(T,np.int64)
    for i in prange(T):
        p=qs[i]
        f=p-1
        for j in range(base+1,p):f=f*j%p
        out[i]=power(f,p-2,p)
    return out

@njit(parallel=True)
def find(base,pr,W,fs,qr,qs,stop):
    out=np.zeros((B//500,4),np.int64)
    for z in prange(B//500):
        lo=base+np.int64(z)*500+1
        for a in range(lo,lo+500):
            for k in range(np.searchsorted(pr,a+1),np.searchsorted(pr,a+H+1)):
                p=pr[k]
                if power((1+W[k,p-1-a])%p,(p-1)//2,p)==p-1:break
            else:continue
            for b in range(a+1,p):
                for l in range(np.searchsorted(pr,b+1),np.searchsorted(pr,b+H+1)):
                    q=pr[l]
                    if power((1+W[l,q-1-a]+W[l,q-1-b])%q,(q-1)//2,q)==q-1:break
                else:continue
                for c in range(b+1,q):
                    for j in range(stop):
                        r=(1+fs[j,a-base]+fs[j,b-base]+fs[j,c-base])%qs[j]
                        if not ((qr[j,r>>6]>>np.uint64(r&63))&np.uint64(1)):break
                    else:
                        out[z,0]+=1
                        out[z,1]=a
                        out[z,2]=b
                        out[z,3]=c
    return out

@njit(parallel=True)
def direct(a,b,c,qs):
    out=np.zeros(len(qs),np.int64)
    for i in prange(len(qs)):
        f=1
        p=qs[i]
        for j in range(2,a+1):f=f*j%p
        r=1+f
        for j in range(a+1,b+1):f=f*j%p
        r+=f
        for j in range(b+1,c+1):f=f*j%p
        out[i]=(r+f)%p
    return out

def main():
    rows=list(csv.DictReader(Path(__file__).with_name('one_large.csv').open(encoding='utf-8')))
    qs=np.array([int(x) for x in list(rows[0])[7:]],np.int64)
    stop=max(i for i,q in enumerate(qs) if any(int(row[str(q)]) for row in rows))
    base=next(int(row['lo'])-1 for row in rows if int(row[str(qs[stop])]))
    qr=np.zeros((T,(int(qs[-1])+63)//64),np.uint64)
    maketable(qr,qs)
    fs=np.empty((T,B+2*H+1),np.int32)
    factorials(fs,qs,base,start(qs,base))
    n=base+B+2*H
    sieve=np.ones(n+1,np.bool_)
    for p in range(2,isqrt(n)+1):
        if sieve[p]:sieve[p*p::p]=False
    pr=np.flatnonzero(sieve[base+1:]).astype(np.int64)+base+1
    out=find(base,pr,windows(pr),fs,qr,qs,stop)
    if out[:,0].sum()!=1:raise ArithmeticError(out[:,0].sum())
    a,b,c=map(int,out[:,1:].sum(axis=0))
    if (a,b,c)!=(71617649,71617676,71617713):raise ArithmeticError('tuple')
    print('exception',a,b,c,flush=True)
    vals=direct(a,b,c,qs[:stop+1])
    for i,(p,x) in enumerate(zip(map(int,qs),map(int,vals))):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):raise ArithmeticError('prime')
        e=pow(x,(p-1)//2,p)
        if (e==p-1)!=(i==stop):raise ArithmeticError(i)
        print(i+1,p,x,e)
    if int(qs[stop])!=100002797 or int(vals[stop])!=22921030:
        raise ArithmeticError('unexpected last witness')
    print('PASS direct')

if __name__=='__main__':main()
