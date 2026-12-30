"""Finite checks for docs/REPEATED_DIFFERENCES.md. Standard library only."""
from collections import Counter, defaultdict
from itertools import product
from math import comb, factorial, isqrt


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


def words(n):
    return list(product((0, 1), repeat=n))


def weight(bits):
    return sum(factorial(i) * bit for i, bit in enumerate(bits, 1))


def scalar_bounds():
    # Include cancellations, not just binary representations.
    for s in range(1, 9):
        f = factorial(s)
        for coefficients in product(range(-2, 3), repeat=s):
            if coefficients[-1] == 0:
                continue
            v = abs(weight(coefficients))
            if v:
                check(f <= 6*v and v <= 4*f, 'leading factorial')
    for d in range(2, 10):
        for x, w, t in product(range(1, 12), repeat=3):
            v = (x+w+t)**d - (x+w)**d - (x+t)**d + x**d
            c = d*(d-1)*w*t
            check(c*x**(d-2) <= v <= c*(x+w+t)**(d-2), 'mixed derivative')


def exact_cutoffs():
    count = 0
    for d, n in product(range(2, 9), (128, 256, 512, 1024)):
        l = (d-1)*n//d
        m = (7*d-5)*n//(7*d)
        v = (7*d-2)*n//(7*d)
        X = factorial(n)
        bound = 4*(factorial(l)*X + factorial(m)*factorial(v))
        check(bound**d < d**d * X**(2*d-1), 'increment uniqueness')
        check(abs(3*(m-l) - 2*(v-m)) <= 5, 'block balance')
        count += 1
    return count


def repeated_example():
    # A translated, deliberately non-asymptotic test of the mixed difference.
    # Enumerate the entire five-digit box. It contains an actual rectangle.
    found = {}
    for bits in words(5):
        s = 136 + weight(bits)
        x = isqrt(s)
        if x*x == s:
            key = bits[3:]
            check(key not in found, 'unique lower part')
            found[key] = (x, weight(bits[:3]))
    a, b, c, d = [found[k] for k in [(0,0), (1,0), (0,1), (1,1)]]
    check((a[0], b[0], c[0], d[0]) == (12, 13, 16, 17), 'test roots')
    check(b[0]-a[0] == d[0]-c[0] == 1, 'same increment')
    check(d[1]-c[1]-b[1]+a[1] == 2*(c[0]-a[0])*(b[0]-a[0]) == 8,
          'exact cancellation')


def row_checks():
    # Exhaust every subfamily of a 2-row, 3-bit array. Use actual signed
    # differences, including differences that occur more than once.
    A, B = 3, 1
    arr = words(A+B)
    short = sum(comb(A, i)*2**i for i in range(A//2+1))
    check(short**2 <= 2**(3*A), 'ternary count')
    for mask in range(1 << len(arr)):
        rows = defaultdict(list)
        for i, z in enumerate(arr):
            if (mask >> i) & 1:
                rows[z[A:]].append(z[:A])
        counts = Counter()
        for row in rows.values():
            near = 0
            for x, y in product(row, repeat=2):
                diff = tuple(a-b for a, b in zip(x, y))
                if 2*sum(map(abs, diff)) <= A:
                    near += 1
                    if x != y:
                        counts[diff] += 1
            check(near*(A+1) >= len(row)**2, 'short pairs')
        k = max(counts.values(), default=0)
        e = mask.bit_count()
        check(e*e <= (A+1)*2**B*(e+k*short), 'aggregate')
    return 1 << len(arr)


if __name__ == '__main__':
    scalar_bounds()
    checks = exact_cutoffs()
    repeated_example()
    arrays = row_checks()
    print('PASS repeated differences:', checks, 'cutoffs, translated rectangle,',
          arrays, 'families and scalar checks')
