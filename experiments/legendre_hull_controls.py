"""Exact lower hull controls for the successive Legendre row argument."""
from functools import lru_cache
from itertools import product
from fractions import Fraction
from random import Random


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def det(x, y, i, j, k):
    return (x[j]-x[i])*(y[k]-y[i]) - (x[k]-x[i])*(y[j]-y[i])


def hull(x, y, start, stop):
    # Keep all points on lower edges, including ties.
    stack = []
    for i in range(start, stop):
        while len(stack) >= 2 and det(x, y, stack[-2], stack[-1], i) < 0:
            stack.pop()
        stack.append(i)
    return stack


def tied(x, y, vertices):
    return any(det(x, y, *vertices[i:i+3]) == 0 for i in range(len(vertices)-2))


@lru_cache(maxsize=128)
def correction(scale, i):
    first = int(scale[0] == 0)
    # Choose -s with 1 < s*scale[i] < 2 and s*scale[i-1] < 1.
    s = (1/scale[i]+min(2/scale[i], 1/scale[i-1]))/2
    # Avoid integral later coordinates as required by the open sets.
    while any((s*l).denominator == 1 for l in scale if l):
        s = (s + 1/scale[i])/2
    row = [(-s*l)//1 for l in scale]
    check(row[first:i] == [-1]*(i-first) and row[i] == -2, row)
    return row


def adjust(x, initial, scale):
    n = len(x)
    first = int(scale[0] == 0)
    y = list(initial)
    rows = []
    removed = set()
    for i in range(first+2, n):
        row = correction(tuple(scale), i)
        while True:
            vertices = hull(x, y, first, i+1)
            if not tied(x, y, vertices):
                break
            u, v, w = vertices[-3:]
            check(w == i and det(x, y, u, v, w) == 0, vertices)
            check(v not in removed, v, removed)
            removed.add(v)
            y = [z+c for z, c in zip(y, row)]
            rows.append(row)
            check(v not in hull(x, y, first, i+1), v)
            check(len(rows) <= n-2, rows)
    if first:
        surviving = hull(x, y, 1, n)
        check(len(rows) + len(surviving)-1 <= n-2, surviving, removed)
        while tied(x, y, hull(x, y, 0, n)):
            row = [0]+[-1]*(n-1)
            y = [z+c for z, c in zip(y, row)]
            rows.append(row)
            check(len(rows) <= n-2, rows)
    lower = hull(x, y, 0, n)
    check(not tied(x, y, lower), x, y, lower)
    check(len(rows) <= n-2, x, initial, rows)
    # Independent supporting line check, including nonconsecutive triples.
    for i, j in zip(lower, lower[1:]):
        check(all(det(x, y, i, j, a) > 0 for a in range(n) if a not in (i, j)), i, j)
    return len(rows)


def test():
    total = tight = 0
    rng = Random(1108)
    for n in range(3, 10):
        choices = [tuple(range(n)), tuple(i*i for i in range(n))]
        for start in (0, 1):
            scale = [Fraction(start+i, start+n-1) for i in range(n)]
            for x in choices:
                for y in product(range(-1, 2), repeat=n):
                    cost = adjust(x, y, scale)
                    total += 1
                    tight += cost == n-2
    for n in range(3, 21):
        for _ in range(100):
            x = sorted(rng.sample(range(4*n), n))
            scale = [Fraction(i, 5*n) for i in sorted(rng.sample(range(1, 5*n), n-1))]
            if rng.randrange(2):
                scale[0] = Fraction(0)
            scale.append(Fraction(1))
            cost = adjust(x, [rng.randrange(-2, 3) for _ in x], scale)
            total += 1
            tight += cost == n-2
    print("Hull tests:", total, "at budget:", tight)


if __name__ == "__main__":
    test()
