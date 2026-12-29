"""Independent allocations and verification of integer inequalities for the joint gap."""
from csv import DictReader
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

import min14_jointgap143 as j
from min14_jointgap143 import K, Y, RULES, require


def domain():
    keys=set()
    for r in DictReader(j.ORDERS.read_text().splitlines()):
        for word in r['remaining_orders'].split():
            w=tuple(map(int,word))
            for m in range(2,8):
                for n in range(m+1,16-m):
                    opts=[[(i,h) for i in range(1+e//m) for h in range(1+e//n)
                           if m*i+n*h==e] for e in w]
                    for p in product(*opts):
                        z=tuple(e-2*n*h for e,(i,h) in zip(w,p))
                        for l in (range(4) if (m,n)==(2,3) else [0]):
                            for k in (3,4,5):
                                keys.add((word,m,n,z,l,k))
    return keys


def proof():
    keys=domain()
    require(len(keys)==5487,'all powers')
    remaining={t:set() for t in j.THEMES}
    for word,m,n,z,l,k,p in j.generate():
        keys.remove((word,m,n,z,l,k))
        if p is None:
            require(k!=5,'fifth')
            remaining[j.THEMES[2*l+k-3]].add(word)
            continue
        mode,a,b,c=p
        w=tuple(map(int,word))
        x,y,h,d=j.LIFT[l]
        # Check all four endpoints of the rectangle, using signed fractions.
        top=max(Fraction(Y)**a*(r*Fraction(y**3,x**2))**b*
                (s*Fraction(d,h**k))**c
                for r,s in product([Fraction(1,2),Fraction(2)],repeat=2))
        power=[e*(a-c)+b*f+k*c for e,f in zip(w,z)]
        if mode==1:
            require(all(sum(power[i:])>=0 for i in range(len(w))),'negative suffix')
            lower=K**sum(power)
        else:
            require(mode==0 and all(i>=0 for i in power),'negative component')
            lower=1
            bound=K
            for i,e in enumerate(w):
                other=gcd(*(w[:i]+w[i+1:]))
                for (q,t),v in RULES.items():
                    if other%q==0 and e%q==t:
                        bound=max(bound,v)
                lower*=bound**power[i]
        require(top<lower,('dual inequality',word,k))
    require(not keys,'omissions')
    rows=list(DictReader(j.TABLE.read_text().splitlines()))
    require(len(rows)==81 and sum(int(r['original_50']) for r in rows)==50,'historical scope')
    for name,words in remaining.items():
        require({w for row in rows for w in row[name].split()}==words,'table')
    canonical={word for row in rows if row['original_50']=='1'
               for name in j.THEMES[4:] for word in row[name].split()}
    require(canonical==set('423 3342 3423 3432 4332'.split()),'five orders')
    require(len(set.union(*(remaining[t] for t in j.THEMES[4:])))==17,'union S')


def corrupted():
    lines=j.FACTS.read_text().splitlines()
    with TemporaryDirectory() as work:
        tmp=Path(work)/'broken.csv'
        def reject(data):
            tmp.write_text('\n'.join(data)+'\n')
            try:
                j.intervals(tmp)
            except ValueError:
                return
            raise ValueError('accepted modified record')
        reject(lines[:-1])
        reject(lines[:1]+lines[2:3]+lines[1:2]+lines[3:])
        for i in (1,4,8,38):
            r=list(map(int,lines[i].split(',')))
            r[-2:]=[Y-x for x in r[-2:]]
            require(r[-2]*r[-1]%Y==1,'modified inverse')
            reject(lines[:i]+[','.join(map(str,r))]+lines[i+1:])


if __name__=='__main__':
    proof()
    corrupted()
    print('All assignments, four corners, scaled intervals and damaged data checked.')
