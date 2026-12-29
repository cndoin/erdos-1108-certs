"""Check the single floor direction for all targets on three integer weights."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd


def check(ok, *args):
    if not ok:
        raise ArithmeticError(*args)


def direction(a, b, c):
    """Return a nonempty open interval of parameters with a common floor vector."""
    if not (0 < a < b < c and gcd(a, b, c) == 1):
        raise ValueError((a, b, c))
    j, r = divmod(c, b)
    g = gcd(a, r)
    if g == 1:
        h = (0, 1, j)
    else:
        d = a // g
        z = (-pow(r // g, -1, d)) % d if d > 1 else 0
        u = d + (-b * z) % d
        l = ((-u - b*z) // d * pow(b, -1, g)) % g
        x = z + d*l
        w = j*u + g
        y, r1 = divmod(b*x + u, a)
        z3, r2 = divmod(c*x + w, a)
        check(r1 == r2 == 0 and d <= u < 2*d and 0 < w < c, a, b, c)
        h = x, y, z3
    lo = max(Q(x, coin) for x, coin in zip(h, (a, b, c)))
    hi = min(Q(x+1, coin) for x, coin in zip(h, (a, b, c)))
    check(lo < hi, a, b, c, h)
    return lo, hi


def test(bound=55):
    triples = simple = multiple = represented = ties = 0
    for coins in combinations(range(1, bound+1), 3):
        a, b, c = coins
        if gcd(a, b, c) != 1:
            continue
        triples += 1
        simple += gcd(a, c % b) == 1
        multiple += c % b == 0
        lo, hi = direction(*coins)
        u = (lo+hi)/2
        cap = 4*c
        price = [None]*(cap+1)
        ways = [0]*(cap+1)
        count = [0]*(cap+1)
        price[0], ways[0], count[0] = 0, 1, 1
        for coin in coins:
            charge = u.numerator*coin//u.denominator
            for i in range(coin, cap+1):
                if not count[i-coin]:
                    continue
                count[i] += count[i-coin]
                alt = price[i-coin]+charge
                if price[i] is None or price[i] > alt:
                    ways[i] = ways[i-coin]
                    price[i] = alt
                elif price[i] == alt:
                    ways[i] += ways[i-coin]
        for v in range(1, cap+1):
            if count[v]:
                represented += 1
                check(ways[v] == 1, coins, v, u)
                if count[v] > 1:
                    ties += 1
                    check(price[v] < u.numerator*v//u.denominator, coins, v)
    print("primitive triples", triples, "coprime branch", simple, "c divisible by b",
          multiple, "represented targets", represented, "multiple representations", ties)


if __name__ == "__main__":
    test()
