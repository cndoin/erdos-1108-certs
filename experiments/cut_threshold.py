"""Local prime costs and their limiting coefficient with exact rationals."""
from fractions import Fraction as Q


def check(test):
    if not test:
        raise ArithmeticError("threshold control failed")


def cost(q, t, j, bonus=True):
    return min(t*j + (bonus and j == 1), (1-t)*max(0, q-j))


def coefficient(q, t, bonus):
    return sum(cost(q, t, j, bonus)/j/(j+1) for j in range(1, q))


def maximum(q, bonus=True):
    # Breakpoints of the minimum of two affine costs for each j.
    ts = {Q(0), 1-Q(2, q)} | {Q(q-j-(bonus and j == 1), q) for j in range(1, q)}
    return max((coefficient(q, t, bonus), t) for t in ts if 0 <= t <= 1-Q(2, q))


def local():
    count = 0
    for j in range(65):
        for e in [0, *range(24, 91)]:
            for b in range(j, j+31):
                extend = j == 1 and e == 0 and b >= 2
                charge = j == 1 and e == 0 and b == 1
                # Raising the modulus preserves both its support and gcd.
                check(j+extend <= b)
                check(min(e, j+extend) == min(e, j))
                check(bool(j+extend) == bool(j))
                check(cost(24, Q(3, 4), j)+2*(not j and e > 0)
                      <= Q(3, 4)*max(0, j-e)+Q(1, 4)*max(0, e-j)+extend+charge)
                count += 1
    return count


if __name__ == "__main__":
    value, param = maximum(24)
    check(value == Q(14320852153, 7138971840) and param == Q(3, 4))
    check(all(maximum(q)[0] < 2 for q in range(2, 24)))
    check(Q(999, 1000)*value > Q(2004, 1000))
    check(Q(11, 12000)-Q(1, 3000) > Q(1, 2000))
    bare, param2 = maximum(48, False)
    check(bare == Q(850045810794635882291, 425011817725165262592) and param2 == Q(19, 24))
    check(all(maximum(q, False)[0] < 2 for q in range(2, 48)))
    check(Q(99999, 100000)*bare > Q(200003, 100000))
    check(Q(23, 2400000)-Q(1, 300000) > Q(1, 200000))
    print("bare threshold and weight", bare, param2)
    print("threshold and weight", value, param, "local tests", local())
