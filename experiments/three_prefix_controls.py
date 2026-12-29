"""Check the one-sided floor choices and the surviving polynomial in THREE_PREFIX."""
from fractions import Fraction as Q
from math import ceil
from itertools import product


def check(value, *data):
    if not value:
        raise ArithmeticError(data)


def pair(r, endpoint):
    # Limit of (floor(1/u), floor(r/u)) as u decreases to endpoint.
    return (ceil(1 / endpoint) - 1, ceil(r / endpoint) - 1)


def bands():
    count = 0
    ratios = sorted({Q(i, d) for d in range(2, 200)
                     for i in range(d+1, 3*d//2+1)})
    for r in ratios:
        check(pair(r, Q(1, 2)) == (1, 2), r)
        if r <= Q(4, 3):
            check(pair(r, Q(1, 3)) == (2, 3), r)
            count += 2
        else:
            check(pair(r, Q(1, 4)) == (3, 5), r)
            check(pair(r, r / 4) == (2, 3), r)
            count += 3
    check(Q(4, 3) in ratios and Q(3, 2) in ratios)
    return count


def polynomials():
    count = 0
    for q in range(2, 21):
        t = {(0, 0): Q(1), (1, 0): Q(1, q), (0, 1): Q(1, q),
             (2, 0): Q(1-q, 2*q*q)}
        f = {(0, 0): Q(1)}
        for _ in range(q):
            out = {}
            for (i, j), a in f.items():
                for (h, k), b in t.items():
                    key = (i+h, j+k)
                    out[key] = out.get(key, 0) + a*b
            f = out
        for e in [(0, 0), (1, 0), (0, 1)]:
            check(f.pop(e) == 1, e)
        check(f.pop((2, 0)) == 0)
        check(f[1, 1] == Q(q-1, q))
        for u, v, want in [(1, 2, {(3, 0), (1, 1)}), (2, 3, {(1, 1)}),
                           (3, 5, {(1, 1)})]:
            vals = {(i, j): u*i+v*j for (i, j), a in f.items() if a}
            check({key for key, n in vals.items() if n == min(vals.values())}
                  == want, q, u, v)
            count += 1
    return count


def top():
    count = 0
    for d in range(2, 181):
        for a in range(4*d//3+1, 3*d//2+1):
            for i, j in product((0, 2, 3, 4, 5), repeat=2):
                if 4*d <= d*i+a*j < min(3*a, 2*d+2*a):
                    check((i, j) == (4, 0), i, j, a, d)
                    count += 1
    check(count)
    return count


if __name__ == "__main__":
    print("one-sided floor pairs", bands(), "polynomial minima", polynomials(),
          "surviving top exponents", top())
