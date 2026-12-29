"""Finite controls for the many-row proof. All comparisons are integral."""
from collections import Counter
from bisect import bisect_left, bisect_right
from itertools import product, combinations
from math import prod


def require(test):
    if not test:
        raise ArithmeticError("column check failed")


def tree():
    # Every nonempty family on four bits. Prefixes are read high bit first.
    for mask in range(1, 1 << 16):
        F = [w for w in range(16) if mask >> w & 1]
        for H in (2, 3):
            if len(F) < H:
                continue
            heavy = []
            for r in range(4, -1, -1):
                c = Counter(w >> r for w in F)
                heavy.append({w for w, t in c.items() if t >= H})
            require(len(F) <= 2*(H-1)*sum(map(len, heavy)))
            P = max(heavy, key=len)
            group = P
            levels = []
            for i in reversed(range(4)):
                bit = {w for w in group if w >> i & 1}
                if 0 < len(bit) < len(group):
                    levels.append(i)
                group = max((bit, group-bit), key=len)
            require(len(group) == 1 and 2**len(levels) >= len(P))
            ref = next(iter(group))
            require(all(any((ref ^ x).bit_length() == i+1 for x in P)
                        for i in levels))
    print("prefix trees=65535")


def overlaps():
    # Exact comparison with a direct scan on smaller boxes.
    def scan(n, pivots, C, brute):
        fac = [1]
        for i in range(1, n+1):
            fac.append(i*fac[-1])
        lo, hi = n//2+1, 58*n//100
        def hits(p, j, q, a, b):
            return bisect_left(fac, (fac[p]*fac[j]+C*fac[q]-1)//(C*fac[q]),
                               a, b+1) < bisect_right(fac, C*fac[p]*fac[j]//fac[q],
                                                       a, b+1)
        bad = set()
        for p in pivots:
            for q in [n, *pivots]:
                if p == q:
                    continue
                a, b = (1, lo-1) if q == n else (lo, hi)
                for j in range(lo, hi+1):
                    clash = hits(p, j, q, a, b)
                    if brute:
                        require(clash == any(fac[p]*fac[j] <= C*fac[q]*fac[l]
                                             and fac[q]*fac[l] <= C*fac[p]*fac[j]
                                             for l in range(a, b+1)))
                    if clash:
                        bad.add(j)
        return hi-lo+1, len(bad)
    scan(120, (74, 80, 87), 50, True)
    width, bad = scan(2400, (1464, 1608, 1728), 12, False)
    # Small n can lose the entire interval. The proof is asymptotic at fixed C.
    print(f"example C=12 columns={width}, removed={bad}")
    width, bad = scan(2400, (1416, 1608, 1776), 3, False)
    require(0 < bad < width)
    print(f"example C=3 columns={width}, removed={bad}")


def columns():
    # All triples of two-choice rows in a 3-column alphabet.
    count = separated = 0
    options = list(combinations(product(range(2), repeat=3), 2))
    for rows in product(options, repeat=3):
        sums = {tuple(map(sum, zip(*v))) for v in product(*rows)}
        count += 1
        if len(sums) == prod(map(len, rows)):
            separated += 1
            require(len(sums) <= 4**3)
    require(0 < separated < count)
    print(f"column arrays={count}, injective={separated}")


if __name__ == "__main__":
    tree()
    overlaps()
    columns()
