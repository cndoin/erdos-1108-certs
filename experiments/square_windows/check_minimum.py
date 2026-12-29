"""Compare small sieve decisions to explicit modular subset enumeration."""
from csv import DictReader
from pathlib import Path
import square_minimum as s

def direct(m,t):
    product=1
    sums=[1]
    for j in range(1,t):
        product*=m+j
        sums += [a+product for a in sums]
    # Independent trial division, testing the actual prefix values.
    p=2
    n=m+t
    while p*p<=n:
        if n%p==0:
            if s.legendre(m,p)%2 and all(a%p for a in sums):return True
            while n%p==0:n//=p
        p+=1
    return n>1 and s.legendre(m,n)%2==1 and all(a%n for a in sums)

def main():
    cap=20000
    f=s.sweep(s.divisors(cap+s.LAST),s.forbidden(),cap)
    for m in range(1,cap+1):
        first=next((t for t in range(1,s.LAST+1) if direct(m,t)),0)
        s.require(f[m]==first,('direct',m,first,f[m]))
    with Path(__file__).with_name('square_minimum.csv').open(encoding='utf-8-sig') as inp:
        rows=list(DictReader(inp))
    s.require(len(rows)==100,'bands')
    left=0
    depth=0
    for j,row in enumerate(rows):
        l,h,n,r,d=map(int,row.values())
        s.require((l,h)==(j*10**6+1,(j+1)*10**6) and n+r==10**6,'band')
        left+=r
        depth=max(d,depth)
    s.require(left==540,'residual')
    print('Direct comparisons',cap,'residual',left,'deepest',depth)

    with Path(__file__).with_name('minimum_billion.csv').open(encoding='utf-8-sig') as inp:
        large=list(DictReader(inp))
    s.require(len(large)==1000 and large[:100]==rows,'ledger overlap')
    remaining=0
    max_depth=0
    for j,row in enumerate(large):
        l,h,n,r,d=map(int,row.values())
        s.require((l,h)==(j*10**6+1,(j+1)*10**6) and min(n,r)>=0 and n+r==10**6,'large band')
        s.require(0<=d<=28 and (d>0)==(r>(2 if j==0 else 0)),'depth')
        remaining+=r
        max_depth=max(max_depth,d)
    s.require((remaining,max_depth)==(1812,15),'billion totals')
    print('Billion ledger residual',remaining,'deepest',max_depth)


if __name__=='__main__':main()
