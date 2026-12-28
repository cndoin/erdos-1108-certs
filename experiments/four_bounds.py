"""Check prefix witnesses, fourth-index bounds and the two higher-power tails."""
from fractions import Fraction as Q
import json
from math import factorial, isqrt
from pathlib import Path
from sys import argv

from minimum_exponents import four as minimum4
from minimum_four import constants, small
from verify_certificates import DEFAULT_CERT_JSON, verify_core_math

TABLE = Path(__file__).with_suffix('.csv')
LIMIT = 1024
MAX6 = 34019143542714492700846705769597040411543384324831849435457230535543547215123160707891200000000000201


def require(ok,context):
    if not ok:
        raise ValueError(context)


def intervals():
    data = json.loads(DEFAULT_CERT_JSON.read_text())
    verify_core_math(data)
    yield 'm,b,c,p,unit,first_d,last_d,count'
    for m,b,lo,hi,largest,cmax in [(6,9,10,201,MAX6,72),(10,12,14,37,245147976757,22)]:
        entries = {r['n3']:int(r['witness_prime_p']) for r in data[f'prefix_{m}_{b}']}
        bounds = []
        for c in range(lo,hi+1):
            p = entries[c]
            # Modular recurrence in place of the full integer calculation.
            f = 1
            s = 0
            for i in range(1,c+1):
                f = f*i%(p*p)
                if i in (m,b,c):
                    s = (s+f)%(p*p)
            u,r = divmod(s,p)
            require(0<u<p and r==0,(m,c,p))
            last = 2*p-1
            bounds.append((last,c))
            yield ','.join(map(str,(m,b,c,p,u,c+1,last,max(0,last-c))))
        require(max(bounds)==(largest,cmax),('maximum',m))
        require([c for last,c in bounds if last<=c]==[hi],('empty',m))
        require(max(end for end,c in bounds if c!=cmax)<(10**58 if m==6 else 10**9),'runner-up')


def exponential_bounds():
    def enclosure(x):
        terms = [x**k/factorial(k) for k in range(41)]
        return sum(terms),sum(terms)+terms[-1]*x/(41-x)
    require(enclosure(Q(69,100))[1]<2<enclosure(Q(7,10))[0],'log 2')
    require(enclosure(Q(2))[0]>7,'log 7')
    # For t >= 1024 and q=5,7, pi(t;q,1)*log(t)/(t-1) <= C.
    C = Q(1,2)*Q(1024,1023)*Q(69,49)
    require(C<Q(71,100) and C*Q(1024,1023)<Q(72,100),'BT')
    require(Q(5,4)+Q(71,100)+Q(7,LIMIT)<Q(4,5)*(Q(69,10)-1),'intercept')


def shifted(q,first):
    ps = [p for p in range(q+1,LIMIT+1,q) if all(p%d for d in range(2,isqrt(p)+1))]
    require(sum(Q(7*p.bit_length(),10*(p-1)) for p in ps)<Q(5,4),('prime sum',q))
    # Remove every factor p == 1 mod q, then divide by 2^q q.
    f = g = 1
    for n in range(1,LIMIT+1):
        f *= n
        a = n
        for p in ps:
            while a%p==0:
                a //= p
        g *= a
        if n>=first:
            d,r = divmod(g,q*2**q)
            require(r==0 and (1+d)**q>1+f//2**q,('shifted power',q,n))


def exponents():
    small()
    constants()
    minimum4()
    exponential_bounds()
    for q,first in [(5,8),(7,10)]:
        shifted(q,first)
        c = 4 if q==5 else 5
        require(8+factorial(c)==2**q and factorial(first)%2**(q+1)==0,'fixed order')
        for d in range(c+1,first):
            s = 2**q+factorial(d)
            # No power at any exponent >= 2 in the seven short cases.
            for k in range(2,s.bit_length()):
                x = 2
                while x**k<s:
                    x += 1
                require(x**k!=s,(c,d,k))
    require(8==2**3 and factorial(6)%16==0,'cube order')


if __name__=='__main__':
    require(len(argv)==1,'no arguments')
    exponents()
    require(TABLE.read_text().splitlines()==list(intervals()),'bounds table')
    print('All 217 earlier triples checked. 216 relevant intervals, 214 nonempty.')
    print('Maximum fourth indices for minima 6 and 10:',MAX6,245147976757)
    print('Checked the finite cases and margins for the fifth and seventh powers.')
