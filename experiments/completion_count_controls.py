"""Independent finite controls for the digit encoding and the order weights."""

from collections import defaultdict
from math import factorial, gcd


def check(condition, where):
    if not condition:
        raise ArithmeticError(where)


def verify_group(N, fac, D, rows):
    # Compute the least separating modulus without using the digits.
    n = 0
    while len({value % fac[n + 1] for value, _ in rows}) < len(rows):
        n += 1
        check(n <= N, ("separation", N, D))
    d = gcd(D, fac[n])
    # Take the longest lower block justified by its exact maximum.
    # Small N is outside the spectral theorem, so no height bound is assumed.
    j = max(i for i in range(n + 1) if sum(fac[1 : i + 1]) < d)
    mask = (1 << (n - j)) - 1
    codes = set()
    for value, bits in rows:
        check(gcd(value, fac[n]) == d, ("common divisor", N, n, value))
        code = (bits >> j) & mask
        check(code not in codes, ("duplicate", N, D, n, j, code))
        codes.add(code)
    check(len(codes) <= 2 ** (n - j), ("cardinality", N, D))
    return int(len(rows) > 1 and j > 0)


def subsets(N):
    fac = [factorial(i) for i in range(N + 2)]
    groups = defaultdict(list)
    values = set()
    for bits in range(1, 1 << N):
        x = sum(fac[i] for i in range(1, N + 1) if bits & (1 << (i - 1)))
        check(x < fac[N + 1] and x not in values, ("digits", bits, x))
        values.add(x)
        groups[gcd(x, fac[N])].append((x, bits))
    hits = sum(verify_group(N, fac, d, group) for d, group in groups.items())
    return len(values), len(groups), hits


def prime_weights():
    # Six times each local charge before scaling the height by three.
    def charge(j, c):
        return 3 * (j == 1) + (max(0, 6 - 2 * c) if c else 0)

    def twice_cost(e):
        return 7 * (e == 1) + 2 * (e == 2)

    for u in range(17):
        for v in range(17):
            check(charge(u, v) + charge(v, u) == twice_cost(u) + twice_cost(v),
                  ("weight", u, v))
    # Exact coefficients in the balancing step, in thousandths.
    check(3 * 364 - 1000 == 4 * 23, "height margin")
    check(3 * 864 == 4 * 648 and 648 + 23 == 671, "difference cost")
    check(4 * 250 == 1000 and 4 * 966 == 42 * 92, "threshold")


if __name__ == "__main__":
    prime_weights()
    words, groups, compressed = map(sum, zip(*(subsets(N) for N in range(1, 17))))
    check(compressed > 0, "nontrivial code coverage")
    print(f"PASS: {words} words, {groups} gcd groups, "
          f"{compressed} nonsingleton groups with discarded low digits, 289 order pairs")
