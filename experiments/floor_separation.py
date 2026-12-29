"""Certify floor separation for every subset of {1,...,V-1}, 2 <= V <= 64."""
from math import gcd

LIMIT = 64


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def breakpoints(v):
    # Each interval has a right endpoint j/d. Approach it from the left.
    yield 1, 1
    for d in range(2, v+1):
        yield 1, d
    for d in range(3, v+1):
        for j in range(2, d):
            if gcd(j, d) == 1:
                yield j, d


def optimum(v, coins, j, d):
    """Minimum cost of a partition, number attaining it, one support mask."""
    cost = [v+1]*(v+1)
    count = [0]*(v+1)
    support = [0]*(v+1)
    count[0], cost[0] = 1, 0
    for x in coins:
        f = (j*x-1)//d
        for y in range(x, v+1):
            candidate = cost[y-x]+f
            if candidate < cost[y]:
                cost[y] = candidate
                count[y] = count[y-x]
                support[y] = support[y-x] | (1 << x)
            elif candidate == cost[y]:
                count[y] += count[y-x]
    return cost[v], count[v], support[v]


def solve(v):
    cuts = list(breakpoints(v))
    nodes = leaves = covered = 0

    def visit(allowed, required):
        nonlocal nodes, leaves, covered
        nodes += 1
        coins = list(bits(allowed))
        for j, d in cuts:
            cost, count, word = optimum(v, coins, j, d)
            if count == 0:
                leaves += 1
                covered += 1 << (allowed ^ required).bit_count()
                return
            if count == 1 and cost < (j*v-1)//d:
                break
        else:
            raise ArithmeticError((v, coins))
        # This word still wins after removal of any coins outside its support.
        covered += 1 << (allowed & ~(required | word)).bit_count()
        for x in bits(word & ~required):
            # First optional support element omitted, in increasing order.
            visit(allowed ^ (1 << x), required)
            required |= 1 << x

    visit((1 << v)-2, 0)
    if covered != 1 << (v-1):
        raise ArithmeticError((v, covered))
    return nodes, leaves, covered


def direct(v, coins):
    if v == 0:
        yield ()
    for i, x in enumerate(coins):
        if x > v:
            break
        for rest in direct(v-x, coins[i:]):
            yield (x,) + rest


def check_optima():
    cases = 0
    for v in range(2, 11):
        for mask in range(0, 1 << v, 2):
            coins = list(bits(mask))
            words = list(direct(v, coins))
            for j, d in breakpoints(v):
                cost, count, support = optimum(v, coins, j, d)
                prices = [sum((j*x-1)//d for x in w) for w in words]
                best = min(prices, default=v+1)
                if (cost, count) != (best, prices.count(best)):
                    raise ArithmeticError((v, coins, j, d))
                if count == 1:
                    expected = sum(1 << x for x in set(words[prices.index(best)]))
                    if support != expected:
                        raise ArithmeticError((v, coins, support))
                cases += 1
    return cases


if __name__ == "__main__":
    print("direct partition comparisons", check_optima(), flush=True)
    tests = [solve(v) for v in range(2, LIMIT+1)]
    print("largest target", LIMIT, "nodes", sum(t[0] for t in tests),
          "unrepresentable leaves", sum(t[1] for t in tests),
          "subsets", sum(t[2] for t in tests))
