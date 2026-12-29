"""Finite support and digit checks for docs/CLUSTER_GRID.md. No height oracle."""
from itertools import combinations, product
from math import factorial, gcd, prod


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def primes(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def support():
    total = common = repeats = 0
    for m in range(1, 22):
        for start in range(m, 5*m + 1):
            g = gcd(start, m)
            b = m // g
            for offsets in product(range(-2, 3), repeat=2):
                values = (start,) + tuple(start + m*t for t in offsets)
                if min(values) <= 0:
                    continue
                reduced = tuple(v // g for v in values)
                a = reduced[0]
                require(gcd(a, b) == 1, values)
                require(tuple(a+b*t for t in offsets) == reduced[1:], values)
                # Projective reductions of x, x+t_i. Test every prime in the
                # support, as well as a fixed list of possible noncontacts.
                actual = set()
                expected = set(primes(b*prod(reduced)))
                for p in expected | {2, 3, 5, 7, 11}:
                    if a % p == 0 or b % p == 0 or any(
                        (a + t*b) % p == 0 for t in offsets
                    ):
                        actual.add(p)
                require(actual == expected, (values, m, actual, expected))
                total += 1
                common += g > 1
                repeats += len(set(values)) != len(values)
    return total, common, repeats


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**j * c * determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j, c in enumerate(rows[0]) if c)


def charts():
    # In affine coordinates the graph differential is dx+dt_i.
    # At infinity use d(1/x)+d(1/t_i). Check a unit maximal minor.
    count = 0
    for k in range(2, 10):
        for s in range(k):
            for active in combinations(range(1, k), s):
                for chart in ("finite", "zero", "infinity"):
                    rows = [[int(j == 0 or j == i) for j in range(k)]
                            for i in active]
                    cols = list(active)
                    if chart != "finite":
                        rows.insert(0, [1]+[0]*(k-1))
                        cols.insert(0, 0)
                    require(determinant([[r[j] for j in cols] for r in rows]) == 1,
                            (k, active, chart))
                    count += 1
    return count


def digits():
    count = groups = 0
    for n in range(2, 14):
        values = [factorial(n)+sum(factorial(i+1) for i in range(n-1)
                                  if mask >> i & 1) for mask in range(2**(n-1))]
        require(len(set(values)) == len(values), n)
        require(min(values) == factorial(n) and max(values) < 2*factorial(n), n)
        for cut in range(n):
            bins = {}
            for mask, value in enumerate(values):
                bins.setdefault(mask >> cut, []).append(value)
                count += 1
            require(len(bins) == 2**(n-1-cut), (n, cut))
            for cluster in bins.values():
                require(max(cluster)-min(cluster) <= 2*factorial(cut), (n, cut))
                groups += 1
    return count, groups


if __name__ == "__main__":
    print("tuples, common divisor, repeats:", support())
    print("unit minors:", charts())
    print("digit assignments, clusters:", digits())
