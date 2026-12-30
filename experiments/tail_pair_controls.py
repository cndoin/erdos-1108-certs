"""Exact controls for docs/UNIFORM_LAST_INDEX.md. No third-party imports."""
from collections import defaultdict
from itertools import combinations
from math import factorial, gcd, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def val(n, p):
    if n <= 0:
        raise ValueError('valuation requires a positive integer')
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def classes(roots, p, e, q):
    """Return h and the partition used in Section 1, including the lost bit."""
    h = min(val(roots[0], p)*q, e)
    check(all(min(val(y,p)*q, e) == h for y in roots), 'common valuation')
    if h == e:
        return h, [roots]
    a, f = h//q, e-h
    modulus = p**(f-int(q == p == 2))
    parts = defaultdict(list)
    for y in roots:
        parts[(y//(p**a)) % modulus].append(y)
    check(len(parts) <= min(q, p), 'class count')
    return h, list(parts.values())


def local_tests():
    checks = singular = lost_bit = 0
    for p in (2, 3, 5, 7, 11, 13):
        for q in (2, 3, 5, 7, 11, 13, 17):
            e = 1
            while p**e <= 2048:
                m = p**e
                table = defaultdict(list)
                for y in range(1, m+1):
                    table[pow(y,q,m)].append(y)
                for roots in table.values():
                    h, groups = classes(roots, p, e, q)
                    singular += int(0 < h < e)
                    if p == q == 2 and h == 0 and e >= 3:
                        lost_bit += int(len(roots) > q)
                    # A subsample of each fiber keeps the pair count small.
                    for group in [roots, *groups]:
                        ys = group[:12]
                        r = len(ys)
                        v = 2*sum(val(b-a,p) for a,b in combinations(ys,2))
                        loss = int(p == q == 2)*q*r*r
                        base = (r*r-q*r)*e
                        check(q*v+loss >= base, 'ordinary local bound')
                        if group is not roots:
                            check(q*v+loss >= base+r*r*(q-1)*(e-h),
                                  'extra term for the common class')
                    checks += 1
                e += 1
    check(singular and lost_bit, 'missing boundary examples')
    return checks, singular, lost_bit


def translated_tests():
    # Actual factorial tails in short finite boxes. Test (2) after raising
    # to q and clearing denominators, with no floating point or log rounding.
    tests = multi = cancellation = 0
    for Y in range(2, 10):
        f = factorial(Y)
        H = min(Y, 5)
        hi = factorial(Y+H)
        terms = [0]
        for j in range(Y, Y+H+1):
            terms += [s+factorial(j) for s in terms]
        tails = set(terms[1:])
        for b in (1, 2, 3, 4, 5, 6, 8, 12, 15):
            g = gcd(f,b)
            D = f//g
            for q in (2, 3, 5, 7):
                table = defaultdict(list)
                for y in range(1, 1501):
                    value = b*y**q
                    if value > f+max(tails):
                        break
                    c = (value-1)%f+1
                    if value-c in tails:
                        table[c].append(y)
                for c, roots in table.items():
                    for p in (2, 3, 5, 7):
                        v = val(f,p)-val(c,p)
                        if v <= 0:
                            continue
                        h, groups = classes(roots, p, val(D,p), q)
                        check(val(D,p)-h == v, 'coefficient cancellation')
                        for ys in groups:
                            r = len(ys)
                            diffs = prod(t-s for s,t in combinations(ys,2))**2
                            lhs = D**(r*r)*p**(r*r*(q-1)*v)
                            rhs = diffs**q * D**(q*r) * 2**(int(q==2)*q*r*r)
                            check(lhs <= rhs, 'Vandermonde lower bound')
                            check(diffs**q <= (3*hi//g)**(r*(r-1)),
                                  'height upper bound')
                            tests += 1
                            multi += int(r >= 2)
                            cancellation += int(r >= 2 and g > 1)
    check(multi and cancellation, 'no nontrivial common roots')
    return tests, multi, cancellation


if __name__ == '__main__':
    print('PASS local fibers, singular, lost bit:', *local_tests())
    print('PASS groups, multiple roots, with coefficient loss:', *translated_tests())
