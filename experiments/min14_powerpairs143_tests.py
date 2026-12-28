"""Adversarial archive checks and an independent count of representations."""
from itertools import product
from math import factorial, gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from min14_powerpairs143 import (FILES, ROOT, Y, K, U, L, X, TESTS, PAIR_COUNTS,
                                archives, check_scans, require, audit, profile)


def change(source,i,j,delta):
    rows=source.splitlines()
    fields=rows[i].split(',')
    fields[j]=str(int(fields[j])+delta)
    rows[i]=','.join(fields)
    return '\n'.join(rows)+'\n'


def mutations():
    original=[(ROOT/f).read_text() for f in FILES]
    with TemporaryDirectory() as tmp:
        paths=[Path(tmp)/f for f in FILES]
        for p,s in zip(paths,original):
            p.write_text(s)
        check_scans(*paths)
        def reject(k,bad):
            paths[k].write_text(bad)
            try:
                check_scans(*paths)
            except ValueError:
                pass
            else:
                raise RuntimeError('accepted a damaged scan')
            paths[k].write_text(original[k])
        for k,s in enumerate(original):
            lines=s.splitlines(keepends=True)
            reject(k,''.join(lines[:-1]))
            reject(k,''.join([lines[0],lines[2],*lines[2:]]))
        a,b,c=original
        for j in (0,1,2,4,5):
            reject(0,change(a,37,j,1))
        reject(0,change(a,1,3,-1))
        # Preserve total to test the comparison with the previous intervals.
        reject(1,change(change(b,24,1,1),25,1,-1))
        reject(1,change(b,446,1,1))
        for j in range(12):
            reject(2,change(c,2,j,1))


def independent(live):
    # Descending recursion, without importing a prior exponent table.
    def lists(budget,maximum,prefix=()):
        if len(prefix)>=2 and gcd(*prefix)==1:
            yield prefix[::-1]
        for e in range(2,min(budget,maximum)+1):
            yield from lists(budget-e,e,prefix+(e,))
    raw=set(lists(15,15))
    require(len(raw)==108,'raw count')
    def minimum(es):
        # Use the gcd of all OTHER exponents for each prime independently.
        floors=[]
        for i,e in enumerate(es):
            g=gcd(*(es[:i]+es[i+1:]))
            floors.append(max([K]+[h for (d,r),h in TESTS.items() if g%d==0 and e%d==r]))
        return prod(a**e for a,e in zip(floors,es))
    require({es for es in raw if minimum(es)<Y}==live,'exponent enumeration')
    ways=profile(live)
    for es in live:
        # For each possible exponent pair, count solutions for each prime.
        # Multiplication avoids building any tuples of assignments.
        count=coprime=0
        for m in range(2,14):
            for n in range(m+1,14):
                sets=[[(i,j) for i,j in product(range(5),repeat=2) if e==i*m+j*n]
                      for e in es]
                u=prod(len(a) for a in sets)
                if u:
                    require((m,n) in PAIR_COUNTS,'unexpected pair')
                count+=u
                coprime+=prod(sum(i*j==0 for i,j in a) for a in sets)
        require(count==len(ways[es]) and coprime==sum(w[2] for w in ways[es]),es)
    require((L-U)**9*X**2<Y<L**9*X**2,'boundary ninth')
    require(L**9*(239801*U)**2<Y<L**9*(239802*U)**2,'boundary square')
    require(sum(map(factorial,(14,17,24,143)))==959920164403200*Y,'fixed input')


if __name__=='__main__':
    mutations()
    _,before=archives([])
    independent(audit(before))
    print('Damaged outputs rejected. Recursive enumeration and representation counts passed.')
