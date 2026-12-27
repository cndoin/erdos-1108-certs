"""Replay the size consequences for the fixed four-term sum.

The factorial residues themselves must be recomputed with the C++ program.
Checking an inverse alone does not establish which factorial was evaluated.
"""
from csv import DictReader
from math import factorial, gcd, prod
from min14_live143 import power_rows
from min14_cap143 import ROOT, R, TESTS, classify, minimum, require

WIDTH = 2**22
BLOCK = WIDTH**2
END = 4*BLOCK
SMALL = tuple(4**j for j in range(1,11))
LARGE = tuple(i*BLOCK for i in range(1,END//BLOCK+1))


def verify_rows(path, expected):
    with path.open() as f:
        rows = list(DictReader(f))
    require(tuple(int(x['K']) for x in rows) == expected, 'factorial coverage')
    r = 1
    i = 0
    for row in rows:
        k = int(row['K'])
        a = int(row['factorial_mod_Y'])
        z = int(row['inverse_mod_Y'])
        require(0<a<R and 0<z<R and gcd(a,R)==1 and a*z%R==1,k)
        if k <= SMALL[-1]:
            while i<k:
                i += 1
                r = r*i%R
            require(a==r,k)
    return int(rows[-1]['K'])


ADDITIONS = (
    ('square', (2,1), 7*10**18),
    ('seventh', (7,2), 24*10**18),
    ('cube', (3,2), 5*10**18),
)


def verify_local(squares, powers):
    with squares.open() as f:
        rows = list(DictReader(f))
    require(len(rows)==4,'four upper square intervals')
    for i,r in enumerate(rows,3):
        require(int(r['lower_exclusive'])==i*10**18 and
                int(r['upper_inclusive'])==(i+1)*10**18,r)
        require(int(r['classes'])==538876800 and int(r['period'])==29682952539240,r)
        require(int(r['through89'])>int(r['through139'])>0 and int(r['pair_hits'])==0,r)
    power_rows(powers,{key:h for label,key,h in ADDITIONS if label!='square'})


def direct_lists(bound, tests=TESTS):
    # Ascending partitions, independently of the previous csv or its budget.
    total = 0
    while bound**(total+1) < R:
        total += 1
    require(total<=17,'budget')
    def generate(rest,start,es):
        if len(es)>1 and gcd(*es)==1:
            factors=[]
            for i,e in enumerate(es):
                g=gcd(*(es[:i]+es[i+1:]))
                limits=[h for (q,t),h in tests.items() if g%q==0 and e%q==t]
                factors.append(max([bound]+limits)**e)
            if prod(factors)<R:
                yield es
        for a in range(start,rest+1):
            yield from generate(rest-a,a,es+(a,))
    return set(generate(total,2,()))


def audit(bounds=LARGE, additions=ADDITIONS):
    old = {es for es,x,label in classify() if label=='open'}
    require(len(old)==131,'input')
    with (ROOT/'min14_cap143.csv').open() as f:
        source = [tuple(map(int,r['exponents'].split())) for r in DictReader(f)
                  if r['first_decisive_test']=='open']
    require(len(source)==len(old) and set(source)==old,'prior list')
    at = {}
    remaining=old
    for k in bounds:
        current = {es for es in old if minimum(es,k)<R}
        require(current<=remaining and current==direct_lists(k),k)
        for es in remaining-current:
            at[es] = k
        remaining = current
    tests = TESTS.copy()
    for label,key,h in additions:
        tests[key]=h
        current={es for es in old if minimum(es,bounds[-1],tests)<R}
        require(current<=remaining and current==direct_lists(bounds[-1],tests),label)
        for es in remaining-current:
            at[es]=label
        remaining=current
    for es in sorted(old,key=lambda x:(len(x),x)):
        yield es,minimum(es,bounds[-1],tests),at.get(es,'open')


def main():
    s=sum(map(factorial,(14,17,24,143)))
    require(s==959920164403200*R,'residual')
    require(verify_rows(ROOT/'min14_factorial143.csv',SMALL+LARGE)==END,'endpoint')
    verify_local(ROOT/'min14_upper143.csv',ROOT/'min14_mixed143.csv')
    print('exponents,final_lower_product,first_decisive_test')
    for es,low,k in audit(LARGE):
        print(' '.join(map(str,es)),low,k,sep=',')


if __name__=='__main__':
    main()
