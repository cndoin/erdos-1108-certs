"""Exact controls for the initial-group identities in PREFIX_POWERS.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def series(weights, coefficients, q, cap):
    """Multinomial expansion with tied exponents combined."""
    out = [Q(0)] * (cap + 1)
    falling = [Q(1)]
    for j in range(cap // weights[0]):
        falling.append(falling[-1] * (Q(1, q) - j))
    for n in product(*(range(cap // w + 1) for w in weights)):
        degree = sum(i * w for i, w in zip(n, weights))
        if degree <= cap:
            out[degree] += falling[sum(n)] * prod(
                Q(a**i, factorial(i)) for i, a in zip(n, coefficients))
    return out


def mul(a, b, cap):
    out = [Q(0)] * (cap + 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b[:cap+1-i]):
                if v:
                    out[i+j] += u*v
    return out


def power(a, q, cap):
    out = [Q(1)]
    for _ in range(q):
        out = mul(out, a, cap)
    return out


def test():
    tuples = contacts = cancellations = 0
    for k in (1, 2, 3):
        for weights in combinations(range(1, 8), k):
            for coefficients in ((1,)*k, (-2, 3, -1)[:k], (2, -2, 4)[:k]):
                for q in (2, 3, 4, 5):
                    cap = 12
                    p = [Q(1)] + [Q(0)] * cap
                    for w, a in zip(weights, coefficients):
                        p[w] = Q(a)
                    root = series(weights, coefficients, q, cap)
                    check(power(root, q, cap) == p, weights, coefficients, q)
                    tuples += 1
                    for cut in range(1, 9):
                        t = root[:cut+1]
                        remainder = [a-b for a, b in zip(power(t, q, cap), p)]
                        e = next((i for i, c in enumerate(remainder) if c), cap+1)
                        f = next((i for i in range(cut+1, cap+1) if root[i]), cap+1)
                        check(e == f, weights, coefficients, q, cut, e, f)
                        if e <= cap:
                            check(remainder[e] == -q*root[e], e, remainder[e])
                        contacts += 1
    for a, b in product(range(-8, 9), repeat=2):
        if a*b == 0:
            continue
        root = series((2, 3), (a, b), 2, 7)
        check(root[:6] == [1, 0, Q(a, 2), Q(b, 2), Q(-a*a, 8), Q(-a*b, 4)], a, b)
        check(root[6] == Q(a**3 - 2*b*b, 16), a, b)
        check(root[7] == Q(3*a*a*b, 16) != 0, a, b)
        if not root[6]:
            cancellations += 1
            check(power(root[:6], 2, 7)[7] == -2*root[7], a, b)
    check(cancellations > 0)
    print("multinomial roots", tuples, "cutoff tests", contacts,
          "tied-weight cancellations", cancellations)


if __name__ == "__main__":
    test()
