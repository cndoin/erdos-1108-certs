"""Independent small-node table and exact tests for the large-exponent sieve."""
from itertools import product
from math import factorial, prod

ROWS = ((2, 3), (3, 3), (5, 4), (7, 3), (11, 4), (13, 4))


def check(test):
    if not test:
        raise ArithmeticError("node sieve control failed")


def order(n, p):
    check(n != 0)
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def values(h):
    # Closed factorial quotients, independent of the Lean recurrence.
    a = [(-1)**j * factorial(h-1)//factorial(h-1-j) for j in range(1, h)]
    for bits in product((0, 1), repeat=len(a)):
        yield 1+sum(x*y for x, y in zip(bits, a))


def table():
    for p, d in ROWS:
        orders = [max(order(v, p) for v in values(h)) for h in range(3, p+3)]
        check(max(orders) == d)
        print(p, orders)
    # Check log(2)/sum(log(p)/(d*(p-1))) < 942/1000 exactly.
    L = 720
    check(all(L % (d*(p-1)) == 0 for p, d in ROWS))
    check(2**(1000*L) < prod(p**(942*L//(d*(p-1))) for p, d in ROWS))


def eval_poly(x, bits):
    y = 1
    a = 1
    for j, b in enumerate(bits, 1):
        a *= x+j
        y += b*a
    return y


def lifts():
    # Hensel tree by direct evaluation, including singular residue classes.
    nonempty = cases = 0
    for p, d in ROWS:
        for bits in product((0, 1), repeat=6):
            roots, mod = [0], 1
            for e in range(1, 2*d+2):
                roots = [x+t*mod for x in roots for t in range(p)
                         if eval_poly(x+t*mod, bits) % (mod*p) == 0]
                mod *= p
                classes = {(x % p, x % p**(e//d)) for x in roots}
                for a in range(p):
                    check(sum(u == a for u, _ in classes) <= d)
                cases += 1
                nonempty += bool(roots)
    check(nonempty > 0)
    return cases, nonempty


def small_remainders():
    count = 0
    for k in range(3, 30):
        for B in range(3, 44):
            for r in range(-7, 8):
                m = k*B+r
                h = next(i for i in range(3, 7) if (m+i) % 2 == 0 and r+i != 0)
                check(r+h != 0 and (m+h) % 2 == 0)
                for t in range(1, 12):
                    check(((k*t+1)*B + t*(r+h)-B) == t*(m+h))
                    if (m+h) % (k*t+1) == 0:
                        check((t*(r+h)-B) % (k*t+1) == 0)
                        count += 1
    return count


if __name__ == "__main__":
    table()
    print("lifting tests and nonempty cases", lifts())
    print("shifted divisions", small_remainders())
