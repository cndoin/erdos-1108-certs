"""Exact checks of 17 local implications for Baker's explicit abc inequality.

This is a conditional result. See min14_abc.md. Run min14_kernel.py first
for the prerequisite b > 10^13. The OPEN snapshot is intentionally fixed.
"""
from math import factorial, gcd, isqrt, prod
from min14_kernel import C, D, OPEN, LIMIT

B = 10**9
EXPECTED = (172,173,181,185,200,210,230,232,261,272)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def no_power(r):
    # Test every possible exponent by exact integer bisection.
    for k in range(2,r.bit_length()):
        lo,hi = 1,1 << ((r.bit_length()+k-1)//k)
        while hi-lo>1:
            mid = (lo+hi)//2
            if mid**k <= r:
                lo = mid
            else:
                hi = mid
        if lo**k == r:
            return False
    return True


def residuals():
    check(C*D == sum(factorial(n) for n in [14,17,24]), 'prefix')
    check(C == 283*2283937 and all(p%i for p in (283,2283937)
          for i in range(2,isqrt(p)+1)), 'constant')
    check(LIMIT == 10**13 and len(OPEN) == 17, 'snapshot')
    result = {}
    for d in OPEN:
        t, rem = divmod(factorial(d), D)
        r = t+C
        check(not rem and gcd(C,t)==1 and gcd(r,D)==1, d)
        check(no_power(r), d)
        result[d] = r
    return result


def verify_rough(values):
    from flint import fmpz
    # primorial_ui(B) is the product of primes <= B, not the first B primes.
    check(fmpz.primorial_ui(10)==210, 'primorial convention')
    check(fmpz.primorial_ui(B).gcd(fmpz(prod(values)))==1, 'small prime divisor')


def upper_radical(d, r, lower):
    ps = [p for p in range(2,d+1) if all(p%i for i in range(2,isqrt(p)+1))]
    u = isqrt(r//lower)
    m = 0
    while B**(m+1) <= u:
        m += 1
    return C*prod(ps)*u, len(ps)+2+m, m


def bound(d, r, lower, cap=None):
    n, w, m = upper_radical(d,r,lower)
    if cap is not None:
        w -= m-min(m,cap)
    # log n < bit_length(n) * 0.694. Verify exp(0.694)>2
    # by a lower Taylor sum using only integers.
    check(sum(694**i*1000**(6-i)*(720//factorial(i)) for i in range(7))
          > 2*720*1000**6, 'log two')
    h = n.bit_length()*694
    check(h >= 1000*w, 'monotone majorant')
    lhs = 5*r*factorial(w)*1000**w
    rhs = 6*n*h**w
    return m, w, lhs, rhs


def report(rows):
    confirmed = []
    print('d,max_omega_R,max_omega_abc,conditional_exclusion,min_omega_if_Baker,E_upper_exponent')
    for d,r in rows.items():
        m,w,lhs,rhs = bound(d,r,LIMIT)
        if lhs > rhs:
            confirmed.append(d)
            upper = minimum = '-'
        else:
            for upper in range(14, 100):
                _,_,a,b = bound(d,r,10**upper)
                if a > b:
                    break
            else:
                raise ValueError('no E bound')
            for minimum in range(2,m+1):
                _,_,a,b = bound(d,r,LIMIT,minimum)
                if a <= b:
                    break
        print(d,m,w,int(lhs>rhs),minimum,upper,sep=',')
    check(tuple(confirmed)==EXPECTED, confirmed)


if __name__ == '__main__':
    rows = residuals()
    import sys
    check(sys.argv[1:] in ([], ['--external-rough']), 'invalid argument')
    if sys.argv[1:]:
        print('Requires independent min14_rough.cpp result.', file=sys.stderr)
    else:
        verify_rough(rows.values())
    report(rows)
