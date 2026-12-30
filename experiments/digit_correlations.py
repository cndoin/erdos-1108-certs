"""Exact integer checks for conditional progression averages and digit carries."""
from collections import Counter
from itertools import product
from math import prod


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def vp(n, p):
    s = 0
    while n:
        n //= p
        s += n
    return s


def weighted(n, p):
    s, w = 0, 1
    while n:
        n, d = divmod(n, p)
        s += d*w
        w = p*w + 1
    return s


def pairs(values, d):
    return Counter(b-a for a, b in zip(values, values[d:]))


def combine(out, high, low):
    for a, na in high.items():
        for b, nb in low.items():
            out[a+b] += na*nb


def carries():
    tests = 0
    for p in (3, 5, 7, 11):
        for b in range(2, 4):
            m = p**b
            values = [weighted(n, p) for n in range(m)]
            require(values == [n+vp(n, p) for n in range(m)], p)
            for ell in range(1, b+1):
                block = p**ell
                low = values[:block]
                high = values[::block]
                for d in range(m):
                    w, u = divmod(d, block)
                    counts = Counter()
                    combine(counts, pairs(high, w), pairs(low, u))
                    back = pairs(low, block-u)
                    combine(counts, pairs(high, w+1),
                            {-j: n for j, n in back.items()})
                    require(counts == pairs(values, d), (p, b, ell, d))
                    tests += 1
    return tests


def crt_periods():
    total = 0
    for bases, exps in (((3, 5), (3, 2)), ((3, 5, 7), (3, 2, 2)),
                        ((5, 7), (2, 2))):
        period = prod(bases)
        moduli = [p**b for p, b in zip(bases, exps)]
        for first in (0, 1, 43, 875, 2573):
            for r in range(1, 1+min((m-1)//(period//p)
                                    for p, m in zip(bases, moduli))):
                counts = Counter()
                for j in range(prod(moduli)):
                    m0 = first + j*period
                    terms = []
                    for p, modulus in zip(bases, moduli):
                        n = first//p + j*(period//p)
                        require(vp(m0, p) == weighted(n, p), (m0, p))
                        if n % modulus + r*(period//p) >= modulus:
                            break
                        terms.append(vp(m0 + r*period, p) - vp(m0, p))
                    else:
                        counts[tuple(terms)] += 1
                factors = [pairs([weighted(n, p) for n in range(m)], r*(period//p))
                           for p, m in zip(bases, moduli)]
                expected = {t: prod(a[v] for a, v in zip(factors, t))
                            for t in product(*factors)}
                require(counts == expected, (bases, first, r))
                total += 1
    return total


if __name__ == "__main__":
    print("carry identities, complete progression periods:", carries(), crt_periods())
