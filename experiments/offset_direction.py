"""Independent exact tests for directions built from a maximal length offset."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def prices(a, d, offsets, j):
    m = a+d*j
    budget = a//j+1
    t = Q((-budget*pow(d, -1, m)) % m, m)
    if t == 0:
        t = Q(1)
    # Exact left limits, including when the slope is integral.
    def left(n):
        return (t.numerator*n-1)//t.denominator
    h = [left(a+i*d) for i in offsets]
    slope = d*t + Q(budget, m)
    check(slope.denominator == 1)
    slope = int(slope)
    for i, hi in zip(offsets, h):
        save = h[0] + slope*i - hi
        want = 0 if i < j else 1 + (i-j)*budget//m
        check(save == want and j*save <= i, a, d, offsets, j, i, hi)
        if j*budget < m and i not in (0, j):
            check(j*save < i, a, d, j, i)
    check(a*slope-d*h[0] == budget, a, d, offsets, j)
    return h


def minima(coins, h, bound):
    cost = [bound+1]*(bound+1)
    length = [-1]*(bound+1)
    ways = [0]*(bound+1)
    cost[0], length[0], ways[0] = 0, 0, 1
    for x, p in zip(coins, h):
        for i in range(x, bound+1):
            if ways[i-x]:
                length[i] = max(length[i], 1+length[i-x])
                alt = cost[i-x]+p
                if alt < cost[i]:
                    cost[i], ways[i] = alt, ways[i-x]
                elif alt == cost[i]:
                    ways[i] += ways[i-x]
    return length, ways


def test():
    directions = tests = repeated = boundary = 0
    for a in range(1, 16):
        for d in range(1, 6):
            if gcd(a, d) != 1:
                continue
            for size in range(1, 9):
                for positive in combinations(range(1, 9), size):
                    offsets = (0,) + positive
                    coins = [a+i*d for i in offsets]
                    for j in positive:
                        directions += 1
                        h = prices(a, d, offsets, j)
                        length, ways = minima(coins, h, 120)
                        for v in range(1, 121):
                            if length[v] < 1:
                                continue
                            y, rem = divmod(v-a*length[v], d*j)
                            if rem or not 1 <= y <= length[v]:
                                continue
                            edge = (d == 1 and a % j == 0)
                            if edge and y > 1 and any(i % j == 0 and j < i <= j*y
                                                     for i in positive):
                                continue
                            check(ways[v] == 1, a, d, offsets, j, v)
                            tests += 1
                            repeated += y > 1
                            boundary += edge
    # At equality the unrestricted repeated-offset test would be false.
    a, d, offsets = 6, 1, (0, 2, 4)
    h = prices(a, d, offsets, 2)
    check(minima([6, 8, 10], h, 16)[1][16] == 2, h)
    print("directions", directions, "targets", tests, "repeated offsets", repeated,
          "boundary", boundary)


if __name__ == "__main__":
    test()
