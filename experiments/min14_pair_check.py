"""Second enumeration for d=142 and 143, using direct integer comparisons."""
import csv
from pathlib import Path
from math import factorial,gcd,prod
DIV = 2**11 * 3**5 * 5**2 * 7**3 * 11**3 * 13**2
from min14_pair import lower_bound


def partitions(n, maximum):
    if n==0:
        yield ()
    else:
        for e in range(min(n,maximum),1,-1):
            for rest in partitions(n-e,e):
                yield (e,)+rest


def check(d,record):
    v=sum(factorial(j) for j in (14,17,24,d))
    r,rem=divmod(v,DIV)
    if rem or gcd(DIV,r)!=1 or not 10**230<r<10**233:
        raise ValueError('size')
    counts=[0]*5
    final=set()
    # Prior 10^9 bound implies sum e <= 25, with 10^10 it is <= 23.
    for n in range(4,26):
        for es in partitions(n,n):
            if gcd(*es)!=1:
                continue
            for i,(floor,tests) in enumerate([
                    (9,[(2,16)]),(10,[(2,16)]),
                    (10,[(2,16),(3,14)]),
                    (10,[(2,16),(3,14),(5,13)]),
                    (10,[(2,16),(3,14),(5,13),(7,12)])]):
                # A prime receives the stronger bound exactly when all
                # other exponents are multiples of the corresponding q.
                lower=[]
                for j,e in enumerate(es):
                    other=gcd(*(es[:j]+es[j+1:]))
                    a=max([floor]+[t for q,t in tests if other%q==0])
                    lower.append((40_000_000_000 if a==10 else 10**a)**e)
                if prod(lower)<r:
                    counts[i]+=1
                    if i==4:
                        final.add(es)
                if i==4 and prod(lower)!=lower_bound(es):
                    raise ValueError(('bound mismatch',es))
    if counts+[max(map(len,final))]!=record:
        raise ValueError((d,counts,record))
    if {es for es in final if len(es)==9}!={(3,)*s+(2,)*(9-s) for s in (1,2,3)}:
        raise ValueError('upper endpoint patterns')
    with Path(__file__).with_name('min14_pair_list.csv').open() as f:
        sets = [tuple(map(int,row["sorted_exponents"].split()))[::-1]
                for row in csv.DictReader(f) if row["passes_"+str(d)]=="1"]
    if len(sets)!=len(final) or set(sets)!=final:
        raise ValueError('pattern list')
    return counts


if __name__=='__main__':
    with Path(__file__).with_name('min14_pair.csv').open() as f:
        rows={int(x[0]):list(map(int,x[1:])) for x in list(csv.reader(f))[1:]}
    for d in (143,142):
        print(d,check(d,rows[d]))
