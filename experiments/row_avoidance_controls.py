"""Finite tests for separating homogeneous monomials by prime orders."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def choose_counts(rows, differences):
    groups = [[] for _ in rows]
    for u in differences:
        a = [dot(u, row) for row in rows]
        i = max(i for i, v in enumerate(a) if v)
        groups[i].append(a)
    counts = [0]*len(rows)
    for i, group in enumerate(groups):
        for k in range(len(group)+1):
            counts[i] = k
            if all(dot(a, counts) for a in group):
                break
        else:
            raise ArithmeticError(group)
    check(sum(counts) <= len(differences), groups)
    correction = [dot(col, counts) for col in zip(*rows, strict=True)]
    check(all(dot(u, correction) != 0 for u in differences), counts, rows)
    return counts


def factorial_order(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def monomial_cases():
    # Match the row choices by actual base-p digits of a common step A.
    # Minima are A, 2A, ..., nA. No distribution theorem is used.
    p = 10007
    check(all(p % d for d in range(2, 101)))
    rng = Random(1108)
    cases = close = compared = 0
    for n, degree in product(range(3, 9), range(2, 7)):
        weights = list(range(1, n+1))
        xs = [Fraction(2, 2*i+1) + Fraction(1, 251) for i in range(1, n)]
        rows = [[int(x*j) for j in weights] for x in xs]
        check(all(row[:i+1] == [0]*(i+1) and row[i+1] == 1
                  for i, row in enumerate(rows)))
        pool = [tuple(indices.count(i) for i in range(n))
                for indices in combinations_with_replacement(range(n), degree)]
        for _ in range(30):
            exps = rng.sample(pool, min(len(pool), rng.randrange(3, 15)))
            differences = [tuple(a-b for a, b in zip(e, f, strict=True))
                           for e, f in combinations(exps, 2)]
            retained = [u for u in differences if dot(u, weights) == 0]
            counts = choose_counts(rows, retained)
            targets = [x for x, count in zip(xs, counts, strict=True)
                       for _ in range(count)]
            if not targets:
                targets.append(Fraction(1, 2*n))
            step = p//(2*n)
            for x in reversed(targets):
                step = p*step + int(p*x)
            check(step*n < p**(len(targets)+1))
            for h, x in enumerate(targets, 1):
                for j in weights:
                    check(j*step//(p**h)-j*(step//(p**h)) == int(j*x), x, j, h)
            orders = [factorial_order(j*step, p) for j in weights]
            check(len({dot(e, orders) for e in exps}) == len(exps), exps, orders)
            cases += 1
            close += len(retained)
            compared += comb(len(exps), 2)
    return cases, close, compared


def signed_cases():
    count = 0
    for p, length in product((2, 3, 5, 7), range(2, 8)):
        for signs in product((-1, 1), repeat=length):
            # All coefficients are p-adic units, including with negative signs.
            value = sum(a*(p*i+1)*p**(i+2) for i, a in enumerate(signs))
            check(value % (p**3) and value % (p**2) == 0)
            count += 1
    return count


if __name__ == "__main__":
    print("Tuples, equal-weight pairs, all pairs:", monomial_cases())
    print("Signed unit tests:", signed_cases())
