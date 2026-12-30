"""Integer checks for completion factors on powers and q-full numbers."""
from fractions import Fraction as Q
from math import prod, gcd


def require(x):
    if not x:
        raise ArithmeticError("order check failed")


def factors(n):
    d = {}
    p = 2
    while p*p <= n:
        while not n % p:
            n //= p
            d[p] = d.get(p, 0) + 1
        p += 1
    if n > 1:
        d[n] = 1
    return d


def check(q, power):
    def f(j):
        return (-j) % q if power else (max(0, q-j) if j else 0)

    def ok(j):
        return j % q == 0 if power else (j == 0 or j >= q)

    for j in range(200):
        require(f(j) == next(i for i in range(q) if ok(j+i)))
    if not power:
        kappa = sum(Q(f(j), j*(j+1)) for j in range(1, q))
        require(kappa == q-sum(Q(1, j) for j in range(1, q+1)))
    data = {a: factors(a) for a in range(1, 201)}
    c = {a: prod(p**f(e) for p, e in row.items()) for a, row in data.items()}
    for m in data:
        for a, row in data.items():
            g = gcd(m, a)
            r = prod(p for p in row if m % p)
            require(((m//g)**(q-1)*c[g]) % c[m] == 0)
            require((a*c[a]) % (r**q*g*c[g]) == 0)
        for t in range(1, 10):
            A = m*c[m]*t**q
            require(A % m == 0 and all(ok(e) for e in factors(A).values()))


if __name__ == "__main__":
    for k in range(2, 10):
        check(k, False)
        check(k, True)
    print("q=2..9, 640000 pairs, 28800 sharpness witnesses")
