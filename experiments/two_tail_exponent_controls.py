"""Arithmetic controls for docs/TWO_TAIL_EXPONENTS.md.

These do not replace the analytic proof, the prime theorem or Lean.
"""
from fractions import Fraction as Q
from math import factorial, gcd
from third_index_controls import check, evaluate, forms


def order(n, p):
    e = 0
    while n >= p:
        n //= p
        e += n
    return e


def test():
    cases = [(9, 3), (16, 4)] + [(p, 1) for p in (5, 7, 11, 13, 17, 19, 23)]
    local = clipped = contacts = 0
    for K, d in cases:
        q = K//d
        units = [x for x in range(K) if gcd(K, x) == 1]
        allowed = [x for x in units if d % gcd(K, x-1) == 0]
        delta = Q(len(allowed), len(units))
        check(delta == {9: Q(5,6), 16: Q(3,4)}.get(K, Q(K-2,K-1)), "density")
        check(delta-Q(1,q) >= Q(1,2), "margin")
        # Test both linear pieces and their intersection for each interval.
        for i in range(13):
            t = 2*i+1
            check((delta-Q(1,q))*t > i, "contact point")
            check(delta*t > i+Q(t+1,q), "right endpoint")
            check((delta-Q(1,q))*2*i >= i, "excluded endpoint")
            for R in (Q(t), t+1/delta, Q(t+2)):
                best = max(delta*min(t,R)-i, delta*R-(i+1))
                check(best >= (delta-Q(1,2))*R+(1-delta)/(2*delta), "rounding")
            A, B, series = forms(q, i)
            check(A[-1] and B[-1], "degree")
            contacts += 1
            for a in (8, 17, 29):
                z = factorial(a)
                for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
                    if p > a or p % K not in allowed:
                        continue
                    for u in (1, 2):
                        if u % p == 0:
                            continue
                        c = u**K
                        for b in (a+1, 2*a, 3*a+1, 7*a):
                            e = min(t*order(a,p), order(b,p))
                            mod = p**e
                            alpha = evaluate(series[:-1], Q(z,c))
                            check(alpha.denominator % p, "integral series")
                            root = alpha.numerator * pow(alpha.denominator,-1,mod) % mod
                            Y = u**d*root % mod
                            check((Y**q-c-z-factorial(b)) % mod == 0, "truncated root")
                            val = (u**d*evaluate(A,Q(z,c))+Y*evaluate(B,Q(z,c)))*c**i
                            check(val.denominator == 1 and val.numerator % mod == 0, "divisibility")
                            local += 1
                            clipped += int(e < t*order(a,p))
    for k in range(2,100001):
        m = k
        for p in (2,3):
            while m%p == 0:
                m //= p
        check((24%k != 0) == (m > 1 or k%9 == 0 or k%16 == 0), "exponent split")
    check(clipped and local > clipped, "both sides")
    print("PASS contacts, local tests, b!-limited tests", contacts, local, clipped)


if __name__ == "__main__":
    test()
