"""Integer tests for suffix normalization and supports. Run under -B -S -O."""
from math import factorial, gcd, prod


def factor(a):
    orders = {}
    p = 2
    while p*p <= a:
        while a % p == 0:
            orders[p] = orders.get(p, 0) + 1
            a //= p
        p += 1
    if a > 1:
        orders[a] = 1
    return orders


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def simple(order, excluded):
    return prod(p for p, h in order.items() if p not in excluded and h == 1)


def radical(order, excluded):
    return prod(p for p in order if p not in excluded)


def main():
    tests = bins = coprime = 0
    for n in range(2, 13):
        small = {p for p in range(2, n+1) if factor(p) == {p: 1}}
        for mask in range(2**(n-1)):
            indices = [i for i in range(1, n) if mask >> (i-1) & 1] + [n]
            tails = {i: sum(factorial(j) for j in indices if j >= i) for i in indices}
            full = tails[indices[0]]
            avoid = small | set(factor(full))
            for i in indices[:-1]:
                a = tails[i] // factorial(i)
                fa = factor(a)
                fresh = simple(fa, avoid)
                check(gcd(fresh, full) == gcd(fresh, full-tails[i]) == 1,
                      (indices, i, fresh))
                if fresh > 1:
                    coprime += 1
                for u in indices:
                    if u > i:
                        break
                    b = factorial(i) // factorial(u)
                    fab = factor(tails[i] // factorial(u))
                    for excluded in (set(), small, avoid, {2, 5, 13}):
                        r = radical(fa, excluded)
                        s = simple(fa, excluded)
                        check((a*s) % (r*r) == 0, (indices, i, r, s))
                        check((b*r) % radical(fab, excluded) == 0, (indices, i, u))
                        tests += 1
                    if i > u:
                        diff = (tails[u]-tails[i]) // factorial(u)
                        check(0 < diff < factorial(i) // factorial(u), (indices, i, u))
                        bins += 1
    print("support comparisons, distinct shift pairs, nontrivial coprime parts:",
          tests, bins, coprime)


if __name__ == "__main__":
    main()
