"""Exact controls for TAIL_DIVISORS.md. No geometric assumptions required."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, lcm


def check(value, *info):
    if not value:
        raise ArithmeticError(info)


def digits(a, coefficients):
    total, term = 1, 1
    for i, sign in enumerate(coefficients, 1):
        term *= a + i
        total += sign * term
    return total


def missing():
    cases = 0
    for h in range(3, 11):
        bound = 3 * factorial(h-1)
        for signs in product((-1, 0, 1), repeat=h-1):
            # Include the term at h and the following term, both zero at -h.
            signed = signs + (1, -1)
            residue = digits(-h, signed)
            check(0 < abs(residue) <= bound and (residue-1) % (h-1) == 0, h, signs)
            for a in (bound+1-h, bound+1, 10**15):
                value = digits(a, signed)
                check(value % (a+h) == residue % (a+h) != 0, h, signs, a)
                cases += 1
    check(digits(-2, (1,)) == 0)
    return cases


def triangle():
    count = equal = 0
    for m in range(1, 81):
        interval = lcm(*range(1, m+1))
        for a in range(200):
            # Smallest positive cofactor preserving all required divisors.
            total = sum(gcd(interval, a+i+1) for i in range(m))
            check(2*total >= m*(m+1), a, m, total)
            equal += 2*total == m*(m+1)
            count += 1
    return count, equal


def constants():
    count = 0
    # Normalize nu_1 to 1. Include the closed endpoint giving 1/18 exactly.
    for n in range(161, 181):
        y = Q(n, 120)
        for j in range(321, 361):
            v = Q(j, 160)
            if 2*v > 3*y:
                continue
            gamma = 1+y-v
            check(gamma/(2*v) >= Q(1, 18), y, v)
            for d in range(3, 31):
                check((d-v)/(d-1) >= gamma, y, v, d)
                count += 1
    check((1+Q(3, 2)-Q(9, 4)) / (2*Q(9, 4)) == Q(1, 18))
    return count


if __name__ == "__main__":
    print("signed residues", missing(), "intervals and equalities", triangle(),
          "width constants", constants())
