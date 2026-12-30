"""Finite tests for the residue bounds and gcd accounting in MULTIPLE_GAPS."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, gcd, lcm, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


@lru_cache(None)
def orders(n):
    if n <= 0:
        raise ValueError(n)
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


@lru_cache(None)
def rad(n):
    return prod(orders(n))


def power_cases():
    count = 0
    for m in range(1, 41):
        a = factorial(m)
        for q in range(2, 16):
            forced = prod(p**(-v % q) for p, v in orders(a).items())
            residue = prod(p**(v % q) for p, v in orders(a).items())
            root = prod(p**((v+q-1)//q) for p, v in orders(a).items())
            for k in (1, 2, 6, 23, 41, 41*43):
                value = (root*k)**q
                l, rem = divmod(value, a)
                check(rem == 0 and l % forced == 0, m, q, k)
                check(l * residue % rad(l)**q == 0, m, q, k)
                count += 1
    # Omitting the normalization correction fails even for small factorials.
    check(factorial(3)*6 == 6**2 and 6 % rad(6)**2 != 0)
    return count


def rational_sums():
    count = 0
    for q in range(2, 21):
        sums = [Fraction(0)]*q
        harmonic = cotangent = Fraction(0)
        for n in range(40):
            for s in range(1, q):
                h = q*n+s
                sums[s] += Fraction(1, h*(h+1))
            harmonic += sum(Fraction(1, q*n+i) for i in range(1, q+1)) - Fraction(1, n+1)
            cotangent += Fraction(1, q*n+1) - Fraction(1, q*n+q-1)
            check(sum(s*x for s, x in enumerate(sums)) == harmonic, q, n)
            check(sum(sums[1:-1]) == cotangent, q, n)
            count += 1
    return count


def signed_cuts(n):
    count = 0
    facts = [factorial(i) for i in range(n+1)]
    # Fix the first sign by overall symmetry. Each later index may be
    # omitted, continue the block with either sign, or start a new one.
    for m in range(1, n+1):
        for word in product((0, 1, -1, 2, -2), repeat=n-m):
            starts, ends, blocks = [m], [m], [facts[m]]
            for i, code in enumerate(word, m+1):
                if code == 0:
                    continue
                term = facts[i] if code > 0 else -facts[i]
                if abs(code) == 2:
                    starts.append(i)
                    ends.append(i)
                    blocks.append(term)
                else:
                    ends[-1] = i
                    blocks[-1] += term
            g = gcd(*blocks)
            top = ends[-1]
            span = facts[top] // facts[m]
            l = abs(sum(blocks)) // facts[m]
            check(g % facts[m] == 0 and l > 0, m, word)
            # Compare supports after primitive normalization, including the sum.
            support = rad(abs(sum(blocks)) // g)
            for b in blocks:
                support = lcm(support, rad(abs(b) // g))
            cover = rad(l) * rad(span) * (abs(blocks[0]) // g)
            for b, s in zip(blocks[1:], starts[1:]):
                cover *= abs(b) // facts[s]
            check(cover % support == 0, m, word)
            gaps = prod(facts[v] // facts[u] for u, v in zip(ends, starts[1:]))
            check(cover*gaps*(g // facts[m]) <=
                  2**len(blocks)*rad(l)*rad(span)*span, m, word)
            check(rad(facts[top-m])*comb(top, top-m) % rad(span) == 0, m, word)
            count += 1
    return count


if __name__ == "__main__":
    print("Power cases:", power_cases())
    print("Rational sums:", rational_sums())
    print("Signed cuts:", signed_cuts(9))
