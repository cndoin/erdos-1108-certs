"""Check simultaneous unique minima on several finite sets of integer vectors."""
from itertools import combinations, product
from random import Random
from math import comb


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def minima(family, w):
    values = [dot(v, w) for v in family]
    return values.count(min(values))


def isolate(groups, d):
    # Each group is a nonempty set of distinct vectors, possibly overlapping
    # other groups. Repeated subgroups are retained in the cost accounting.
    if d == 0:
        check(all(len(g) == 1 for g in groups))
        return ()
    parts = []
    for group in groups:
        fibers = {}
        for v in group:
            fibers.setdefault(v[-1], []).append(v[:-1])
        parts.append(fibers)
    partial = isolate([g for f in parts for g in f.values()], d-1)
    budget = sum(len(f)-1 for f in parts)
    excluded = set()
    for f in parts:
        intercept = {a: min(dot(v, partial) for v in g) for a, g in f.items()}
        spent = set()
        for t in range(budget+1):
            best = min(a*t+b for a, b in intercept.items())
            ties = [a for a, b in intercept.items() if a*t+b == best]
            if len(ties) > 1:
                charged = max(ties)
                check(charged not in spent and charged > min(f))
                spent.add(charged)
                excluded.add(t)
        check(len(spent) < len(f))
    check(len(excluded) <= budget)
    k = min(set(range(budget+1)) - excluded)
    w = partial+(k,)
    check(sum(w) <= sum(len(g)-1 for g in groups))
    check(all(minima(g, w) == 1 for g in groups), groups, w)
    return w


def main():
    basis = 0
    for d in range(2, 21):
        group = [tuple(int(i == j) for j in range(d)) for i in range(d)]
        check(sum(isolate([group], d)) == d-1)
        basis += 1
    # Exhaust all nonempty subsets of the two small grids.
    exhaustive = 0
    for d, size in ((2, 3), (3, 2)):
        pool = list(product(range(size), repeat=d))
        for k in range(1, len(pool)+1):
            for g in combinations(pool, k):
                isolate([g], d)
                exhaustive += 1
    check(exhaustive == (2**9-1)+(2**8-1))
    rng = Random(1108)
    families = groups = pairs = budget = used = 0
    for d in range(1, 9):
        for _ in range(100):
            pool = []
            for _ in range(rng.randrange(1, 6)):
                g = sorted({tuple(rng.randrange(-2, 3) for _ in range(d))
                            for _ in range(rng.randrange(1, 16))})
                pool.append(g)
                groups += 1
                pairs += comb(len(g), 2)
                budget += len(g)-1
            used += sum(isolate(pool, d))
            families += 1
    print("Basis, exhaustive grid tests:", basis, exhaustive)
    print("Families, groups, pairs, linear budget, actual cost:",
          families, groups, pairs, budget, used)


if __name__ == "__main__":
    main()
