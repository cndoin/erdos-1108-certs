"""Sieve binary factorial digits of powers by lifting their exponent classes.

No big powers are constructed unless a small exponent passes the initial tests.
Uses only Python integers, including under -B -S -O.
"""
import argparse
import json
from math import gcd


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def factor_primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
        while n % p == 0:
            n //= p
        p += 1
    if n > 1:
        yield n


def digits(x):
    indices = []
    i = 1
    while x:
        x, d = divmod(x, i+1)
        if d > 1:
            return None
        if d:
            indices.append(i)
        i += 1
    return indices


def coprime_part(b, y):
    while (g := gcd(b, y)) > 1:
        b //= g
    return b


def lift(y, b, unit, old):
    """Return the new period and its index. unit is the new coprime modulus."""
    if unit == 1:
        return 1, 1
    step = pow(y, old, unit)
    if step == 1:
        return old, 1
    residue = step
    for d in range(2, b+1):
        residue = residue*step % unit
        if residue == 1:
            return old*d, d
    raise ArithmeticError((y, b, "period lift exceeds radix"))


def scan(y, bound, depth, audit=False):
    require(y >= 2 and bound >= 2 and depth >= 2, "invalid bounds")
    # For k >= depth, every prime dividing y has stabilized through depth!.
    hits = []
    for k in range(2, min(depth, bound+1)):
        if (d := digits(y**k)) is not None:
            hits.append([y, k, d])
    if depth > bound:
        return hits, 0, 0, 0
    unit, place, period = 1, 1, 1
    # Each state represents a residue by its first exponent >= depth.
    states = [depth]
    tried = branches = 0
    for b in range(2, depth+1):
        modulus = place*b
        unit *= coprime_part(b, y)
        next_period, size = lift(y, b, unit, period)
        if audit:
            require(pow(y, next_period, unit) == 1 % unit, (y, b, "period"))
            for p in factor_primes(next_period):
                require(pow(y, next_period//p, unit) != 1 % unit,
                        (y, b, "nonminimal period"))
        nxt = []
        for a in states:
            accepted = 0
            cur = pow(y, a, modulus)
            step = pow(y, period, modulus) if size > 1 else 1
            for j in range(size):
                k = a + j*period
                if k > bound:
                    break
                tried += 1
                if cur < 2*place:
                    nxt.append(k)
                    accepted += 1
                cur = cur*step % modulus
            require(accepted <= 2, (y, b, a, "digit count"))
            if accepted == 2:
                require(gcd(b, y) == 1, (y, b, a, "singular branch"))
                if place % b == 0:
                    require(size == b, (y, b, a, "short return"))
                branches += 1
        states, period, place = nxt, next_period, modulus
        if not states:
            return hits, b, tried, branches
    # Never claim a solution from congruences alone.
    remaining = sum((bound-a)//period + 1 for a in states)
    require(remaining <= 10000, (y, "unresolved classes", remaining, depth))
    for a in states:
        for k in range(a, bound+1, period):
            require(k*y.bit_length() <= 200000,
                    (y, k, "increase --depth to check this candidate"))
            if (d := digits(y**k)) is not None:
                hits.append([y, k, d])
    return hits, depth, tried, branches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, default=150)
    parser.add_argument("--bound", type=int, default=10**20)
    parser.add_argument("--depth", type=int, default=96)
    parser.add_argument("--first", type=int, default=2)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    require(2 <= args.first <= args.bases, "empty interval")
    if args.audit:
        for y in range(2, 81):
            direct = [[y, k, d] for k in range(2, 451)
                      if (d := digits(y**k)) is not None]
            for depth in (6, 13, 27):
                found = scan(y, 450, depth, audit=True)[0]
                require(sorted(found) == direct, (y, depth, "brute comparison"))
    hits = []
    max_b = tests = branches = 0
    for y in range(args.first, args.bases+1):
        found, b, work, splits = scan(y, args.bound, args.depth)
        hits.extend(found)
        max_b = max(max_b, b)
        tests += work
        branches += splits
    print(json.dumps(dict(first=args.first, last=args.bases, max_exponent=args.bound,
                          depth=args.depth, max_radix=max_b, lift_tests=tests,
                          splits=branches, hits=sorted(hits)), indent=2))


if __name__ == "__main__":
    main()
