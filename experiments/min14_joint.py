"""Reconstruct the exponent lists after the joint local checks.
Prerequisites and scope in min14_joint.md. No abc assumption.
"""
from csv import DictReader
from math import factorial, gcd, prod
from pathlib import Path
from min14_pair import D,C,require,lower_bound
from min14_pair_list import survivors

ROOT = Path(__file__).parent
B = 40_000_000_000
SQUARE = 10**18


def rules():
    out = {(2,1):SQUARE}
    with (ROOT/'min14_joint.csv').open() as f:
        for row in DictReader(f):
            q,e,limit = map(int,(row['q'],row['e'],row['limit']))
            require(gcd(q,e)==1 and 0<e<q and int(row['hits'])==0,row)
            out[q,e] = max(out.get((q,e),0),limit)
    return out


def floors(es, tests):
    limits = [B]*len(es)
    for (q,e),bound in tests.items():
        positions = [i for i,x in enumerate(es) if x%q]
        if len(positions)==1 and es[positions[0]]%q==e:
            i = positions[0]
            limits[i] = max(limits[i],bound)
    return tuple(limits)


def minimum(es,tests):
    return prod(p**e for p,e in zip(floors(es,tests),es))


def residual(d):
    return C+factorial(d)//D


def audit():
    x,y = residual(142),residual(143)
    require(y==143*x-142*C and gcd(x,y)==1,'adjacent identity')
    tests = rules()
    for d,expected in ((142,453),(143,456)):
        r = residual(d)
        patterns = survivors(d)
        require(len(patterns)==expected,d)
        for es in sorted(patterns,key=lambda es:(len(es),es)):
            low = minimum(es,tests)
            require(lower_bound(es)<=low and lower_bound(es)<r,es)
            yield d,es,low,low<r


if __name__=='__main__':
    print('d,exponents,coefficient,power_of_ten,passes')
    for d,es,x,ok in audit():
        y=0
        while x%10==0:
            y+=1
            x//=10
        print(d,' '.join(map(str,es)),x,y,int(ok),sep=',')
