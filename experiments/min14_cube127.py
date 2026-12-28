"""Consequences for d=143. The CSV checks do not replace the C++ runs."""
from collections import Counter
from csv import reader
from itertools import product
from math import isqrt
from pathlib import Path
from sys import argv

from min14_base143 import derive
from min14_frontier143 import (ROOT, R, UNIT, BLOCK, TESTS, ADDITIONS,
                               counts, direct_lists, frontier, require)
from min14_live143 import arithmetic
from min14_groups143 import split

K, Z = 27*BLOCK, 127*UNIT
archive = ROOT/'min14_cube127.csv'


def verify(path):
    with path.open() as f:
        rows = reader(f)
        require(next(rows)==['first','stop','through193','hits'], 'header')
        data = [tuple(map(int,row)) for row in rows]
    require(len(data)==64, 'incomplete run')
    for i,(lo,hi,n,h) in enumerate(data):
        require((lo,hi)==(1108800*i,1108800*(i+1)), 'gap or overlap')
        require(n>0 and h==0, 'hit or empty block')
    require(data[-1][1]*24*26==44281036800, 'progressions')
    return sum(row[2] for row in data)


def allocations(es):
    # Enumerate every Y=z^2 u^3 assignment, allowing common factors.
    return product(*(range(e%2,e//3+1,2) for e in es))


def table(old,new):
    yield 'exponents,canonical_family,min_Omega_u,max_Omega_u,assignments,raised_prime_exponent,status'
    labels = lambda xs: ' '.join(map(str,xs))
    for es in sorted(old,key=lambda e:(len(e),e)):
        weights = list(map(sum,allocations(es)))
        exceptional = [e for e in es if e%3]
        raised = exceptional[0] if [e%3 for e in exceptional]==[2] else ''
        yield ','.join(map(str,(labels(es),labels(dict(split(es))),min(weights),max(weights),
                               len(weights),raised,'open' if es in new else 'excluded')))


def analyze():
    arithmetic()
    require(K**15<R<K**16 and (26*BLOCK)**9*Z**5<R<K**9*Z**5,'size')
    m = 126681512991050402867
    require(K**9*m**5<R<=K**9*(m+1)**5 and m<Z,'fifth threshold')
    t = 126469632160334304603
    require(K**9*Z**2*t**3<R<=K**9*Z**2*(t+1)**3 and t<Z,'largest prime in u')
    v = 30557498612803761
    require(K**3*Z**2*v**9<R<=K**3*Z**2*(v+1)**9,'ninth')
    old = {es for es,g,status in frontier() if status=='open'}
    rules = {**TESTS, **{key:h for _,key,h in ADDITIONS}, (2,1):24*UNIT}
    require(direct_lists(K,rules)==old,'old frontier')
    new = direct_lists(K,{**rules,(3,2):Z})
    require(new<old and old-new=={(3,5,6),(3,3,3,5)}, 'difference')
    require(counts(new)==(72,33,10),'classification')
    family = {tuple(sorted([2*i for i in a]+[3*i for i in b])) for a,b in derive()}
    require(len(family)==33 and family<=new,'coprime bases')
    raised = {es for es in family if [e%3 for e in es if e%3]==[2]}
    require(len(raised)==9,'prime floors')
    top, conflict, histogram = set(),set(),Counter()
    for es in old:
        ways = list(allocations(es))
        if es in new:
            histogram[min(map(sum,ways)),max(map(sum,ways)),len(ways)]+=1
        for b in ways:
            a = tuple((e-3*j)//2 for e,j in zip(es,b))
            require(all(2*i+3*j==e and i>=0 for i,j,e in zip(a,b,es)),es)
            if sum(b)<4:
                continue
            require(sum(b)==4 and sum(a)==1,es)
            (conflict if b[a.index(1)] else top).add(es)
    require(conflict==old-new and top=={(2,3,9),(2,3,3,6),(2,3,3,3,3)},'extremal')
    require(histogram=={(1,1,1):24,(2,2,1):23,(3,3,1):14,(4,4,1):1,
                        (1,3,2):8,(2,4,2):2}, 'all representations')
    changed = {es for es in new if [e%3 for e in es if e%3]==[2]}
    require(changed-raised=={(5,6),(3,5),(3,3,5)},'other families')
    path = ROOT/'min14_cube127_lists.csv'
    require(path.read_text().splitlines()==list(table(old,new)), 'list archive')
    print('72 lists, 33 coprime square-cube cases, 12 stronger prime bounds (9 coprime square-cube)')
    print('Largest possible z for Omega(u)=4:',isqrt((R-1)//K**12))
    print('Minimum Omega(u), maximum Omega(u), assignments, lists')
    for key,n in sorted(histogram.items()):
        print(*key,n)


if __name__=='__main__':
    require(len(argv) in (1,2),'optional path to replay')
    total = verify(archive)
    require(total==2443715316,'through 193')
    if len(argv)==2:
        require(Path(argv[1]).read_bytes()==archive.read_bytes(),'replay differs')
    print('Through 193:',total,'with', 'replay' if len(argv)==2 else 'archive only')
    analyze()
