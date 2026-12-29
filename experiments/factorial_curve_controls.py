"""Exact checks for docs/FACTORIAL_CURVE.md, including negative slopes."""
from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def det(rows):
    a = [list(row) for row in rows]
    d, sign = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            i = next((i for i in range(j+1,len(a)) if a[i][j]), None)
            if i is None:
                return 0
            a[j], a[i] = a[i], a[j]
            sign = -sign
        for i in range(j+1,len(a)):
            for l in range(j+1,len(a)):
                u = a[i][l]*a[j][j]-a[i][j]*a[j][l]
                check(u % d == 0, 'Bareiss division')
                a[i][l] = u//d
        d = a[j][j]
    return sign*a[-1][-1]


def value(n):
    return factorial(n) if n >= 0 else Fraction((-1)**(n % 2),factorial(-n-1))


def ratios(n, step):
    if step > 0:
        return prod(range(n+1,n+step+1)), 1
    return 1, prod(range(n+step+1,n+1))


def verify_shift(a, n, p, r, terms, size):
    # Compare a rationally normalized determinant after clearing each row
    # with the determinant formed directly from factorial values.
    original, cleared, denominator = [], [], 1
    for h in range(size):
        ua, va = ratios(a,p*h)
        un, vn = ratios(n,r*h)
        row_multiplier = vn**2
        denominator *= row_multiplier
        check(va == 1 and vn != 0, 'unexpected pole')
        original.append([Fraction(value(a+p*h)**i * value(n+r*h)**j,
                                  value(a)**i * value(n)**j) for i,j in terms[:size]])
        cleared.append([ua**i * un**j * vn**(2-j) for i,j in terms[:size]])
    check(all(c == x*ratios(n,r*h)[1]**2 for h,row in enumerate(cleared)
              for c,x in zip(row, original[h])), 'row normalization')
    # Clear by columns independently, to test the determinant identity.
    scales = [prod(x.denominator for x in col) for col in zip(*original)]
    integral = [[int(x*m) for m,x in zip(scales,row)] for row in original]
    check(det(integral)*denominator == det(cleared)*prod(scales), 'normalized minor')
    return det(cleared)


def sign(x):
    return (x > 0)-(x < 0)


def check_sign_runs(rows):
    checked = 0
    for start in range(len(rows)):
        for end in range(start+2,len(rows)+1):
            for k in range(1,min(len(rows[0]), end-start)+1):
                signs = {sign(det([r[:k] for r in rows[i:i+k]]))
                         for i in range(start,end-k+1)}
                if len(signs) != 1 or 0 in signs:
                    break
                for indices in combinations(range(start,end),k):
                    check(sign(det([rows[i][:k] for i in indices])) in signs,
                          'nonconsecutive minor')
                    checked += 1
    return checked


def test():
    terms = [(0,0), (1,0), (0,1), (1,1), (2,0), (0,2)]
    cases = [(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]
    checked = tails = 0
    for p, r in cases:
        a, n = 2, 32
        rows = [[factorial(a+t*p)**i * factorial(n+t*r)**j for i,j in terms]
                for t in range(10)]
        checked += check_sign_runs(rows)
        for k in range(1,len(terms)+1):
            verify_shift(a,n,p,r,terms,k)
            v = verify_shift(a+42*p,n+42*r,p,r,terms,k)
            check(v != 0, 'nonzero tail example')
            tails += 1
    # Generate curves by interpolation of the constant term at each point.
    order_tests = 0
    for a,n in combinations(range(1,25),2):
        u,v = factorial(a),factorial(n)
        c = -(5*u*u-3*u*v+7*v)
        values = [5*u*u,-3*u*v,7*v,c]
        orders = [((x & -x).bit_length()-1) for x in values if x]
        check(sum(values) == 0 and orders.count(min(orders)) >= 2, 'minimum tie')
        for t in (a,n):
            f = factorial(t)
            check((f & -f).bit_length()-1 == t-t.bit_count(), 'binary digit sum')
        order_tests += 1
    print('PASS sign checks, tail minors, valuation ties:',checked,tails,order_tests)


if __name__ == '__main__':
    test()
