"""Independent prime-power replay of the base-powers ledger through 10^100.

The modular checks use only the prime powers changed by each new radix.
A nonempty set after the final filter is an error, not a hit.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from json import loads
from math import factorial, lcm
from pathlib import Path

CUT = 256
LIMIT = 10**100


def demand(ok, obj):
    if not ok:
        raise ArithmeticError(obj)


def changes():
    powers = {}
    result = []
    for n in range(2, CUT+1):
        x = n
        changed = []
        for p in range(2, n+1):
            if x % p == 0:
                while x % p == 0:
                    x //= p
                    powers[p] = p * powers.get(p, 1)
                changed.append((p, powers[p]))
        result.append((factorial(n-1), changed))
    return result


TABLE = changes()


def period(y, p, power):
    if y % p == 0:
        return 1
    # Start with Euler's exponent for this prime power, remove unused factors.
    t = power // p * (p-1)
    for q in range(2, p+1):
        while t % q == 0 and pow(y, t//q, power) == 1:
            t //= q
    demand(pow(y, t, power) == 1, (y, power, t))
    return t


def small(y):
    hits = []
    val = y
    for k in range(2, CUT):
        val *= y
        rest = val
        indices = []
        for i in range(1, val.bit_length()+2):
            r = rest % (i+1)
            if r > 1:
                break
            if r:
                indices.append(i)
            rest = (rest-r)//(i+1)
            if rest == 0:
                hits.append([y, k, indices])
                break
    return hits


def replay(y):
    hits = small(y)
    states = [(CUT, 0)]
    step = 1
    count = 0
    for n, (place, changed) in enumerate(TABLE, 2):
        mod = 1
        new = step
        for p, pe in changed:
            new = lcm(new, period(y, p, pe))
            mod *= pe
        demand(place % mod != 0, n)
        nxt = []
        for a, prefix in states:
            # The two possible prefixes have distinct residues modulo mod.
            lo, hi = prefix % mod, (prefix+place) % mod
            power = pow(y, a, mod)
            ratio = pow(y, step, mod)
            for k in range(a, min(a+new, LIMIT+1), step):
                count += 1
                if power == lo:
                    nxt.append((k, prefix))
                elif power == hi:
                    nxt.append((k, prefix+place))
                power = (power*ratio) % mod
        states, step = nxt, new
        if not states:
            return hits, n, count
    raise ArithmeticError(("unresolved", y, states[:2]))


def main():
    cmd = ArgumentParser(description=__doc__)
    cmd.add_argument("--jobs", type=int, default=1)
    cmd.add_argument("--bases", type=int, default=10000)
    args = cmd.parse_args()
    data = loads(Path(__file__).with_name("base_powers_10000.json").read_text("utf8"))
    demand((data["first"], data["last"], data["max_exponent"]) == (2, 10000, LIMIT),
           "ledger range")
    demand(2 <= args.bases <= 10000, args.bases)
    roots = range(2, args.bases+1)
    if args.jobs == 1:
        results = list(map(replay, roots))
    else:
        with ProcessPoolExecutor(args.jobs) as ex:
            results = list(ex.map(replay, roots, chunksize=100))
    all_hits = [item for row in results for item in row[0]]
    demand(all_hits == [item for item in data["hits"] if item[0] in roots], all_hits)
    print("last base, highest radix, transitions, pairs, values:", args.bases,
          max(row[1] for row in results), sum(row[2] for row in results),
          len(all_hits), len({y**k for y, k, _ in all_hits}))


if __name__ == "__main__":
    main()
