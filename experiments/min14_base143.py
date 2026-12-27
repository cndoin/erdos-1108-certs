"""Derive the d=143 coprime square-cube cases directly from the two bases."""
from csv import DictReader
from math import factorial
from pathlib import Path


def check(condition):
    if not condition:
        raise ValueError('base classification mismatch')


def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least,n+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest


def derive():
    total = sum(factorial(i) for i in (14,17,24,143))
    y,rem = divmod(total,959920164403200)
    k,unit = 20*2**44,10**18
    l = 24*unit
    check(rem==0 and k**16>y and l**3*k**12>y and l**9*k**4>y)
    check(l**3*unit**10>y and k**6*(2*unit)**8>y)
    check(pow(y,10,31) not in (0,1))
    for b in [(1,),(1,1),(1,1,1),(1,1,1,1),(3,),(1,3)]:
        cap = (15-3*sum(b))//2
        if b==(1,):
            cap = min(cap,5)
        if b==(3,):
            cap = min(cap,1)
        for n in range(1,cap+1):
            for a in partitions(n):
                if a==(3,) or (a,b) in [((5,),(1,)),((4,),(1,1))]:
                    continue
                yield a,b


def main():
    cases = list(derive())
    rows = {tuple(sorted([2*x for x in a]+[3*x for x in b])) for a,b in cases}
    check(len(rows)==len(cases)==33)
    check([sum(b==(1,)*i for a,b in cases) for i in range(1,5)]==[16,9,5,1])
    check(all(a==(1,) for a,b in cases if 3 in b))
    check({a for a,b in cases if 1 not in a}=={(2,),(4,),(2,2),(2,3)})
    # The cases are already fixed before opening any historical list.
    with Path(__file__).with_name('min14_frontier143.csv').open() as f:
        reference = [tuple(map(int,r['exponents'].split())) for r in DictReader(f)
                     if r['outer_exponents']=='2 3' and r['first_decisive_test']=='open']
    check(len(reference)==len(rows) and set(reference)==rows)
    print('Direct classification matches all 33 square-cube cases')


if __name__=='__main__':
    main()
