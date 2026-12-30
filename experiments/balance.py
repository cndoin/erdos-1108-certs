"""Exact check of the two price functions and the primitive support rule."""
from fractions import Fraction as Q
from math import gcd, lcm


def check(test):
    if not test:
        raise ArithmeticError("cut balance control failed")


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def support():
    count = 0
    for A in range(1, 201):
        for B in range(1, 201):
            F = A+B
            d = gcd(A, B)
            W = lcm(A, B, F)
            check(W*d*d == A*B*F)
            for p in (2, 3, 5, 7, 11):
                b, e, u = (valuation(x, p) for x in (B, F, W))
                check((b == e == u) == ((A//d)*(B//d)*(F//d) % p != 0))
                if u == 1 and e == 0:
                    check(valuation(A*B, p) == 1)
                count += 1
    return count


def price(j, allowed, den, num):
    # Minimize over possible orders instead of using the stated formulas.
    # For fixed u,e first try b=j or the first b >= 2, and b=u.
    return min(den*(u-j)+num*(b-e)+2*den*(b == e == u)
               + 2*den*(j == b == 1)
               for e in allowed for u in (max(j, e), max(j, e)+1)
               for b in {j, j+1, u} if b <= u)


def coefficients():
    x = [price(j, (0, *range(13, 70)), 13, 10) for j in range(1, 61)]
    check(x[12:] == [3]*48)
    full = sum(Q(z, 13*j*(j+1)) for j, z in enumerate(x[:12], 1))+Q(3, 13*13)
    y = [price(j, range(0, 60, 12), 4, 3) for j in range(1, 36)]
    power = sum(Q(z, 4*j*(j+1)) for j, z in enumerate(y, 1))
    check(full == Q(80153, 40040))
    check(power == Q(11688153958739, 5834486985600))
    check(Q(9999, 10000)*min(full, power) > 2+Q(1, 2000))
    check(Q(5, 60000)-Q(1, 40000) > Q(1, 20000))
    return full, power


if __name__ == "__main__":
    print("primitive support tests", support())
    print("weighted sums", coefficients())
