"""Independently minimize prime costs under the local mixed hypotheses."""
from fractions import Fraction as Q


def check(test):
    if not test:
        raise ArithmeticError("mixed cut check failed")


def allowed(row, j, b, e):
    if j == 0:
        return e == 0 or e >= (4 if row == 2 else 3)
    if row == 1:
        return j > 2 or b >= 4
    if row == 2:
        return b >= 3 and (j > 3 or e == 0 or e >= 5)
    if row == 3:
        return b >= 3 and (j > 5 or e % 3 == 0)
    return (j > 13 or b % 3 == 0) and (j > 3 or e == 0 or e >= 3)


def minimum(row, j, c, d):
    # u above max(b,e) need only be tried at the next integer.
    return min(d*(u-j)+c*(b-e)+2*d*(b == e == u)
               + d*(j == 0 and u == 1 and e == 0)
               for b in range(j, 46)
               for e in range(46) if allowed(row, j, b, e)
               for u in (max(b, e), max(b, e)+1))


def coefficients():
    cases = [(1, 3, [10, 7], 0, Q(37, 18)),
             (2, 5, [16, 11, 6], 0, Q(31, 15)),
             (1, 3, [9, 6, 3, 1, 2], 1, Q(181, 90)),
             (1, 4, [11, 7, 3]+[9, 5, 1]*3+[9], 1, Q(72481, 36036))]
    for row, (c, d, head, tail, expected) in enumerate(cases, 1):
        costs = [minimum(row, j, c, d) for j in range(41)]
        check(costs[0] >= 2*d)
        m = len(head)
        check(costs[1:m+1] == head and min(costs[m+1:]) >= tail)
        k = sum(Q(z, d*j*(j+1)) for j, z in enumerate(head, 1))+Q(tail, d*(m+1))
        check(k == expected and k > Q(201, 100))
        check(Q(999, 1000)*k-2 > Q(1, 200))
        print(row, k, "local costs", costs[1:m+1], "tail minimum", min(costs[m+1:]))
    check(Q(1, 3000)-Q(1, 10000) > Q(1, 5000))


if __name__ == "__main__":
    coefficients()
