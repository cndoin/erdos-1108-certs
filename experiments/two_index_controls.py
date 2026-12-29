"""Exact finite checks for docs/TWO_INDEX_DETERMINANT.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

from factorial_curve_controls import check, det


def order(n, p):
    if not n:
        raise ValueError('zero has no finite order')
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def matrix_case(p, q, s, L, rng):
    k, E = L//2, 5
    modulus = p**E
    exponents = [x for x in product(range(L), repeat=s) if sum(x) < L]
    size = 2*len(exponents)
    check(size == 2*comb(L+s-1,s), 'column count')
    # Exact points with z^q = 1 + p^E * sum(coords) and z = 1 mod p^2.
    # All rows share the base point (0,...,0,1) in the expansion.
    rows = []
    for i in range(size):
        z = 1 + modulus*(i+1)
        amount = (z**q-1)//modulus
        if s == 1:
            coords = [amount]
        else:
            u = rng.randrange(1,amount)
            coords = [u,amount-u]
        monomials = []
        for exps in exponents:
            y = coords[0]**exps[0]
            if s == 2:
                y *= coords[1]**exps[1]
            monomials.append(y)
        rows.append(monomials + [y*z for y in monomials])
        approx, coefficient = Q(0), Q(1)
        for j in range(k):
            term = coefficient*modulus**j
            check(order(term.numerator,p)-order(term.denominator,p) >= (E-2)*j,
                  'coefficient order')
            approx += term*sum(coords)**j
            coefficient *= (Q(1,q)-j)/(j+1)
        error = z-approx
        check(error == 0 or order(error.numerator,p)-order(error.denominator,p) >= k*(E-2),
              'truncation order')
    d = det(rows)
    check(d != 0, 'toy determinant should be nonzero')
    check(order(d,p) >= comb(k+s-1,s)*k*(E-2), 'determinant valuation')
    return size


def test():
    rng = Random(1108)
    sizes = [matrix_case(p,q,s,L,rng)
             for p,q in [(2,2),(2,3),(3,2),(3,3),(5,5),(5,7)]
             for s in [1,2] for L in [2,4]]
    small = Q(1,17)
    both = Q(1,32)
    check(1-small == 16*small, 'single exponent balance')
    check(1-both == 16*both+15*both, 'all exponent balance')
    for r in range(4,20):
        check(r-3+31*both == r-2-both, 'prefix summation')
    print('PASS nonzero determinants:',len(sizes),'largest dimension:',max(sizes))


if __name__ == '__main__':
    test()
