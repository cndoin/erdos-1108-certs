"""Independent controls for the graded proof with comparable factorials."""

from fractions import Fraction as Q
from itertools import product
from collections import Counter
from functools import cache
from math import factorial, gcd


def check(condition, case):
    if not condition:
        raise ArithmeticError(case)


@cache
def reduce_monomial(i, j, k):
    if i == 0 or k == 0:
        return Counter({(i, j, k): 1})
    return reduce_monomial(i-1, j+2, k-1) + reduce_monomial(i, j+1, k-1)


def graded_tests():
    # For x=a!, z=(a+1)!, w=(a+2)!, use xw=z^2+xz.
    # The leading monomial xw divides precisely the discarded monomials.
    samples = [(factorial(a), factorial(a+1), factorial(a+2)) for a in (3, 9, 17)]
    total = 0
    for degree in range(12):
        basis = set()
        for i in range(degree + 1):
            for j in range(degree + 1 - i):
                k = degree - i - j
                reduced = [(c, *powers) for powers, c in reduce_monomial(i, j, k).items()]
                for _, r, s, v in reduced:
                    check(min(r, s, v) >= 0 and min(r, v) == 0 and r+s+v == degree, "graded")
                    basis.add((r, s, v))
                for x, z, w in samples:
                    check(x**i * z**j * w**k ==
                          sum(c*x**r * z**s * w**v for c, r, s, v in reduced),
                          ("reduction", i, j, k))
                total += 1
        check(len(basis) == 2*degree + 1, ("dimension", degree))
    return total


def budget_tests():
    total = 0
    for l, q, den in product(range(1, 41), (2, 3, 4, 5, 7, 11), (10, 100, 10000)):
        beta = 1/Q(q) + 1/Q(den)
        eps = (q*beta-1)/(2*l*q*beta)
        check(q*((1+eps*beta)**l-1) > (1+eps)**l-1, (l, q, den))
        total += 1
    return total


def forced_branches():
    total = 0
    for k, q in [(8, 2), (3, 3), (5, 5), (7, 7), (11, 11), (13, 13), (31, 31)]:
        units = [p for p in range(k) if gcd(k, p) == 1]
        good = [p for p in units if (k//q) % gcd(p-1, k) == 0]
        check(q*len(good) > len(units), (k, q))
        total += 1
    return total


if __name__ == "__main__":
    print(f"PASS: {graded_tests()} homogeneous reductions, {budget_tests()} margins, "
          f"{forced_branches()} branch counts")
