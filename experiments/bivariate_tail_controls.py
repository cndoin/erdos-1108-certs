"""Finite arithmetic controls for the two-variable contact argument.

The small examples exercise the linear equations and both valuation levels.
Only the area and budget tests here use the theorem's actual degree parameters.
"""

from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm


def check(ok, details):
    if not ok:
        raise ArithmeticError(details)


def area_checks():
    n = 0
    for k, d, q, H, delta in ((3, 1, 3, 4350, Q(1, 2)), (8, 4, 2, 5000, Q(3, 4))):
        units = [p for p in range(k) if gcd(k, p) == 1]
        good = [p for p in units if d % gcd(k, p - 1) == 0]
        check(Q(len(good), len(units)) == delta and q * d == k, "classes")
        t = 3000
        check(q * (H - 25)**2 > (q - 1) * (t + 26)**2 + (2*t + 26)**2, "area")
        check(H < (1 + delta) * t, "size")
        for R in [Q(1), Q(4, 3), Q(3, 2), Q(17, 7), Q(9), Q(2499, 100), Q(25)]:
            r, s = R.numerator, R.denominator

            def count(cut):
                v = int(s * cut)
                check(v == s * cut, ("integrality", cut, R))
                size = sum((v - r*j + s - 1)//s for j in range((v + r - 1)//r))
                check(cut**2 <= 2 * R * size <= (cut + 1 + R)**2, ("area", cut, R))
                return size

            check(q * (count(H - R) - count(t)) > count(2*t) - count(t), (k, R))
            n += 1
    return n


def entry(row, col, q):
    """Coefficient at row after substituting T=(1+X+Z)^(1/q)."""
    i, j, h = col
    a, b = row[0] - i, row[1] - j
    if min(a, b) < 0:
        return Q(0)
    x = Q(comb(a + b, a))
    for m in range(a + b):
        x *= Q(h - m*q, q*(m + 1))
    return x


def auxiliary(t, R, q):
    rows = [(i, j) for i in range(2*t) for j in range(2*t) if t <= i + R*j < 2*t]
    cols = [(i, j, h) for h in range(q) for i, j in rows]
    cols.sort(key=lambda m: m[0] + R*m[1] + R*m[2]/q)
    # Exact column elimination. Stop at the first dependence.
    basis = {}
    for m, col in enumerate(cols):
        v = [entry(row, col, q) for row in rows]
        coeffs = {m: Q(1)}
        for i, x in enumerate(v):
            if not x:
                continue
            if i not in basis:
                basis[i] = ([z/x for z in v], {j: z/x for j, z in coeffs.items()})
                break
            vv, cc = basis[i]
            for j in range(i, len(rows)):
                v[j] -= x * vv[j]
            for j, z in cc.items():
                coeffs[j] = coeffs.get(j, 0) - x*z
        else:
            scale = lcm(*(x.denominator for x in coeffs.values()))
            P = {cols[j]: int(z*scale) for j, z in coeffs.items() if z}
            check(P and len({h for i, j, h in P}) > 1, "trivial form")
            for row in rows:
                check(sum(z*entry(row, col, q) for col, z in P.items()) == 0, row)
            return P
    raise ArithmeticError("no dependence")


def valuation_factorial(a, p):
    e = 0
    while a:
        a //= p
        e += a
    return e


def probe(P, t, R, q, p, u):
    # Scale X=x/c, Z=z/c and T=Y/u^d. Hensel lift the root independently.
    a, b = 3*p + 1, 3*p + 1 + int(R*p)
    m = min(valuation_factorial(a, p), Q(valuation_factorial(b, p), 1) / R)
    c = u**(3 if q == 3 else 8)
    modulus = p**int(2*t*m)
    x = factorial(a) * pow(c, -1, modulus) % modulus
    z = factorial(b) * pow(c, -1, modulus) % modulus
    roots = [r for r in range(1, p) if pow(r, q, p) == 1]
    for residue in roots:
        y = residue
        for _ in range(int(2*t*m).bit_length()):
            if (y**q - 1 - x - z) % modulus == 0:
                break
            y = (y - (y**q - 1 - x - z) * pow(q*y**(q-1), -1, modulus)) % modulus
        check((y**q - 1 - x - z) % modulus == 0, "root lift")
        v = sum(coef * x**i * z**j * y**h for (i, j, h), coef in P.items())
        e = int((2 if residue == 1 else 1)*t*m)
        check(v % p**e == 0, (t, R, q, p, u, residue))
    return 1, len(roots) - 1


if __name__ == "__main__":
    budgets = area_checks()
    forms = main = other = 0
    for t in (2, 3, 4, 5):
        for R in (Q(1), Q(3, 2), Q(2), Q(7, 3)):
            for q in (2, 3):
                P = auxiliary(t, R, q)
                forms += 1
                for p in (13, 17, 19, 31):
                    for u in (1, 2):
                        m, n = probe(P, t, R, q, p, u)
                        main += m
                        other += n
    print(f"PASS: {budgets} exact budgets, {forms} forms, {main} distinguished and "
          f"{other} other root probes")
