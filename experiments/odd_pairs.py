"""Calculate the sharp two-prime obstructions and exhibit weaker multiples."""
from math import factorial, gcd

TESTS = (
    (3, 5, 1, 1, 5), (3, 7, 2, 1, 7),
    (3, 11, 13, 2, 27), (3, 13, 25, 4, 54),
    (3, 17, 74, 9, 153), (3, 19, 45, 5, 95),
    (5, 7, 1, 1, 7), (5, 11, 2, 1, 11),
)


def solutions(m, d):
    # At n carry x/gcd(m,n!) where x is the sum of digits below n.
    states = [(1, (1,))]
    for n in range(2, d):
        f = factorial(n)
        g = gcd(m, f)
        div = gcd(m, (n+1)*f) // g
        states = [(x//div, digits+extra) for t, digits in states
                  for x, extra in ((t, ()), (t+f//g, (n,))) if x % div == 0]
    if factorial(d) % m:
        raise ArithmeticError((m, d))
    for _, indices in states:
        if min(indices) != 1 or len(indices) != len(set(indices)):
            raise ArithmeticError(indices)
        if sum(map(factorial, indices)) % m:
            raise ArithmeticError((indices, m))
    return [indices for _, indices in states]


if __name__ == "__main__":
    for p, q, a, b, d in TESTS:
        m = p**a * q**b
        if solutions(m, d):
            raise ArithmeticError((p, q, a, b))
        for r in (p, q):
            w = solutions(m//r, d)
            if not w:
                raise ArithmeticError((m, r, d))
            print(f"{p}^{a} * {q}^{b} / {r}", min(w, key=len))
