"""Exact integer consequences of the original --long output and square scans.
Replay both C++ computations separately, as described in min14_frontier143.md.
"""
from csv import DictReader
from collections import Counter
from min14_factorial143 import (ROOT, R, require, BLOCK, direct_lists, TESTS,
                                 ADDITIONS, audit)
from min14_long143 import validate
from min14_groups143 import split, recover

UNIT = 10**18


def scans(path, start, stop):
    with path.open() as f:
        data = [tuple(map(int, row.values())) for row in DictReader(f)]
    require(len(data) == stop-start, 'interval count')
    for i, (a,b,c,t,x,y,h) in enumerate(data, start):
        require((a,b,c,t) == (i*UNIT,(i+1)*UNIT,538876800,29682952539240), i)
        require(x > y > 0 and h == 0, i)
    return sum(v[4] for v in data), sum(v[5] for v in data)


def signature(es):
    groups = split(es)
    require(recover(groups) == es, es)
    return tuple(dict(groups))


def counts(rows):
    return len(rows), sum(signature(es) == (2,3) for es in rows), len(set(map(signature,rows)))


def cost(es, k, l):
    # Apply only the prime floor and the unique odd exponent test to old rows.
    odd = [e for e in es if e%2]
    z = odd[0] if len(odd) == 1 else 0
    return k**(sum(es)-z)*l**z


def frontier():
    n = validate()
    require(scans(ROOT/'min14_ninth143.csv',7,21) == (50723078465,45385993), 'old scans')
    require(scans(ROOT/'min14_tail143.csv',21,24) == (10869341489,9724809), 'new scans')
    with (ROOT/'min14_factorial143_patterns.csv').open() as f:
        rows = [tuple(map(int,r['exponents'].split())) for r in DictReader(f)
                if r['first_decisive_test']=='open']
    old = {es for es,_,reason in audit() if reason=='open'}
    require(len(rows)==len(old) and old==set(rows) and counts(old)==(106,50,11), 'input')
    tests = {**TESTS, **{key:v for _,key,v in ADDITIONS}}
    def remaining(j, h):
        k, l = j*BLOCK, h*UNIT
        subset = {es for es in old if cost(es,k,l)<R}
        require(direct_lists(k,{**tests,(2,1):l})==subset,(j,h))
        return subset
    stages = [('19H',remaining(19,21)), ('20H',remaining(20,21)),
              ('21H',remaining(21,21)), ('24e18',remaining(21,24))]
    a,b,c,d = [s for _,s in stages]
    require(a == old and d < c < b < a, 'nesting')
    require([counts(s) for s in (b,c,d)]==[(84,43,10),(75,34,10),(74,33,10)], 'counts')
    require(all(sum(es)==16 for es in a-b), 'weight 16')
    require(all([e for e in es if e%2]==[3] and sum(es)==15 for es in b-c), 'lone cube')
    require(c-d=={(2,2,9)}, 'lone ninth')
    require(remaining(20,24)==d==remaining(n,24), 'alternate order')
    require(n==27 and remaining(26,21)==c and remaining(27,21)==d, 'old square bound')
    v = 20983944041803268458
    require((27*BLOCK)**4*v**9 < R <= (27*BLOCK)**4*(v+1)**9, '27H ninth')
    require(Counter(map(len,d))=={2:12,3:27,4:22,5:10,6:3}, 'distinct primes')
    require({es for es in d if len(es)==6}=={(2,)*(6-i)+(3,)*i for i in (1,2,3)}, 'six')
    require({es for es in d if 9 in es}=={(2,9),(2,3,9)}, 'ninth')
    for m,z,bound in [(4,9,23978015620102960484),(12,3,22344650699345750939)]:
        require((20*BLOCK)**m*bound**z < R <= (20*BLOCK)**m*(bound+1)**z, 'integer bound')
    for es in sorted(old,key=lambda e:(signature(e),len(e),e)):
        first = next((label for label,s in stages if es not in s),'open')
        yield es,signature(es),first


if __name__ == '__main__':
    print('exponents,outer_exponents,first_decisive_test')
    for es,qs,test in frontier():
        print(' '.join(map(str,es)),' '.join(map(str,qs)),test,sep=',')
