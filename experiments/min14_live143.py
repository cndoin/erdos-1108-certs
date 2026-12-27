"""Rebuild d=143 from small modular witnesses and eleven power bounds.

Standard library only. The coverage inputs are computational hypotheses
to replay as described in min14_live143.md. No abc assumption.
"""
from csv import DictReader
from math import factorial, gcd, prod, isqrt
from pathlib import Path

ROOT = Path(__file__).parent
D = 2**11 * 3**5 * 5**2 * 7**3 * 11**3 * 13**2
S = sum(map(factorial, (14, 17, 24, 143)))
R = S // D
B = 1_800_000_000_000
PI = ((0, 0), (40, 1711955433), (150, 6075437956), (500, 19308136142),
      (800, 30341383527), (1000, 37607912018), (1800, 66227858344))
# Moduli witnessing that R is not a q-th power, for each prime q <= 18.
WITNESSES = {2:13, 3:31, 5:31, 7:29, 11:23, 13:53, 17:103}
EXTRA = {(7,6):10**18, (5,3):10**18, (3,1):10**18, (3,2):10**18}
HIGH = {(11,2):10**18, (7,4):10**17, (5,2):10**17, (5,1):6*10**18}
OLD = {(5,4):10**17, (7,1):10**15}
RULES = {(2,1):10**18, **OLD, **EXTRA, **HIGH}


def require(ok, context):
    if not ok:
        raise ValueError(context)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def arithmetic():
    require(S == D*R and gcd(D,R) == 1 and B**18 < R < B**19, 'size')
    require(set(WITNESSES) == {i for i in range(2,19) if prime(i)}, 'coverage')
    for q,p in WITNESSES.items():
        require(prime(p) and (p-1)%q == 0 and pow(R,(p-1)//q,p) not in (0,1), q)


def coverage(path):
    with path.open() as f:
        data = [tuple(int(row[k]) for k in ('lower_exclusive','upper_inclusive',
                                            'primes','divisors')) for row in DictReader(f)]
    require(data == [(a*10**9,b*10**9,y-x,0)
                     for (a,x),(b,y) in zip(PI,PI[1:])], 'prime intervals')
    require(data[-1][1] == B, 'endpoint')


def power_rows(path, expected, historical=False):
    found = {}
    with path.open() as f:
        for row in DictReader(f):
            q,e,h = (int(row[k]) for k in ('q','e','limit'))
            if historical and expected.get((q,e)) != h:
                continue
            require((q,e) not in found and int(row['hits']) == 0, row)
            require(0 < e < q and prime(q) and h > int(row['step']) > 0, row)
            require(int(row['classes']) > 0 and int(row['union_survivors']) >= 0, row)
            found[q,e] = h
    require(found == expected, path)


def partitions(total, largest):
    if not total:
        yield ()
    for e in range(min(largest,total), 1, -1):
        for rest in partitions(total-e,e):
            yield rest+(e,)


def lower(es):
    limits = []
    for i,e in enumerate(es):
        other = gcd(*(es[:i] + es[i+1:]))
        limits.append(max([B] + [h for (q,t),h in RULES.items()
                                 if other%q == 0 and e%q == t]))
    return prod(h**e for e,h in zip(es,limits))


def audit():
    arithmetic()
    for total in range(4,19):
        for es in partitions(total,total):
            if len(es) >= 2 and gcd(*es) == 1:
                yield es,lower(es)


def main():
    coverage(ROOT/'min14_rough143.csv')
    power_rows(ROOT/'min14_extra143.csv', EXTRA)
    power_rows(ROOT/'min14_high143.csv', HIGH)
    power_rows(ROOT/'min14_joint.csv', OLD, historical=True)
    print('exponents,coefficient,power_of_ten,passes')
    for es,x in audit():
        ok = x < R
        n = 0
        while x%10 == 0:
            n += 1
            x //= 10
        print(' '.join(map(str,es)),x,n,int(ok),sep=',')


if __name__ == '__main__':
    main()
