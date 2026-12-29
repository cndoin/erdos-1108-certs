"""Exact tests for the four-weight arithmetic progression construction."""
from fractions import Fraction as Q
from math import gcd


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def slopes(a, d):
    if a < 1 or d < 1 or gcd(a, d) != 1:
        raise ValueError((a, d))
    # -epsilon, shifted by one, maximizes length for all targets.
    longest = [a+i*d-1 for i in range(4)]
    if a <= 2:
        return longest, longest

    def at(i, numerator, offsets, want):
        m = a+i*d
        t = Q((numerator * pow(d, -1, m)) % m, m)
        h = [int((a+j*d)*t) for j in range(4)]
        f = int(d*t)
        check(h == [h[0]+f*j+offsets[j] for j in range(4)], a, d, i, h)
        check(h[0]*d-f*a == want, a, d, i, h)
        return h

    first = at(1, 1, [0, 1, 1, 1], 1-d)
    if a <= 4:
        return first, longest
    k = a//2
    return first, at(2, k+2*d, [0, 1, 2, 2], k)


def optimum(coins, h, cap):
    cost = [cap+1]*(cap+1)
    count = [0]*(cap+1)
    cost[0], count[0] = 0, 1
    for x, price in zip(coins, h):
        for n in range(x, cap+1):
            alt = cost[n-x]+price
            if alt < cost[n]:
                cost[n], count[n] = alt, count[n-x]
            elif alt == cost[n]:
                count[n] += count[n-x]
    return count


def test():
    pairs = targets = second = 0
    for a in range(1, 81):
        for d in range(1, 51):
            if gcd(a, d) != 1:
                continue
            pairs += 1
            coins = [a+i*d for i in range(4)]
            h1, h2 = slopes(a, d)
            cap = 10*coins[-1]
            first = optimum(coins, h1, cap)
            other = optimum(coins, h2, cap)
            for v in range(1, cap+1):
                r = (v*pow(d, -1, a)) % a if a > 1 else 0
                expected = v >= d*r and r <= 3*((v-d*r)//a)
                check(bool(first[v]) == bool(other[v]) == expected, a, d, v)
                if expected:
                    targets += 1
                    check((other if r % 3 == 1 else first)[v] == 1, a, d, v, r)
                    second += first[v] > 1
    print("progressions", pairs, "representable targets", targets,
          "first-direction ties resolved", second)

    coins = [5, 6, 7, 8]
    cuts = sorted({Q(j, x) for x in coins for j in range(x)})
    for t in cuts:
        ways = optimum(coins, [int(x*t) for x in coins], 14)
        check(max(ways[12:]) == 2, t, ways)
    print("counterexample intervals", len(cuts))


if __name__ == "__main__":
    test()
