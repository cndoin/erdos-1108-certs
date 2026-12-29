"""Finite checks for both ends of the powerful-prefix sieve. Standard library."""
from collections import defaultdict
from itertools import product
from math import factorial


def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, p))]


def require(condition):
    if not condition:
        raise ArithmeticError("prefix sieve cross-check failed")


def check_fibres():
    good = nontrivial = peak = 0
    for d in range(1, 11):
        # Indices t-d-1,...,t-2, with t=2p. Keep t-1 external.
        weights = [(-1)**i * factorial(d) // factorial(d-i) for i in range(d)]
        raw = [sum(x*w for x, w in zip(bits, weights))
               for bits in product((0, 1), repeat=d)]
        require(len(set(raw)) == 2**d)
        # Test the signed-vector criterion separately from the fibres.
        short = {sum(x*w for x, w in zip(v, weights))
                 for v in product((-1, 0, 1), repeat=d)
                 if 0 < 2*sum(map(abs, v)) <= d}
        require(0 not in short)
        for p in primes(4096):
            if p <= d+1 or any(a % p == 0 for a in short):
                continue
            good += 1
            fibres = defaultdict(list)
            for i, a in enumerate(raw):
                fibres[a % p].append(i)
            for row in fibres.values():
                require(len(row) <= d+1)
                peak = max(peak, len(row))
                nontrivial += int(len(row) > 1)
                for i, x in enumerate(row):
                    for y in row[:i]:
                        require(2*(x ^ y).bit_count() > d)
    require(nontrivial > 0)
    print(f"good (length,prime) pairs={good}, non-singleton fibres={nontrivial}, peak={peak}")


def check_prefixes():
    # Compare with every binary prefix, using no prime assumptions on the suffix.
    tested = 0
    for m in range(3, 17):
        ps = [p for p in primes(m) if 2*p > m]
        fact = [factorial(i) for i in range(2*m+1)]
        initial = [fact[m]]
        for i in range(m+1, 2*m+1):
            initial += [a+fact[i] for a in initial]
        actual = {a for a in initial if all(a % (p*p) == 0 for p in ps)}
        frontier = {fact[m]}
        start = m+1
        for p in ps:
            t = 2*p
            lo = max(start, t-6)
            if lo < t:
                # This checks the change of weights against literal factorials.
                unit = fact[lo] // p
                require(unit % p != 0)
                for i in range(lo, t):
                    w = (-1)**(i-lo)*factorial(t-lo-1)//factorial(t-i-1)
                    require((unit*w - fact[i]//p) % p == 0)
            for i in range(start, t):
                frontier |= {a+fact[i] for a in frontier}
            frontier = {a for a in frontier if a % (p*p) == 0}
            start = t
        for i in range(start, 2*m+1):
            frontier |= {a+fact[i] for a in frontier}
        require(actual == frontier)
        tested += len(initial)
    print(f"literal prefixes checked={tested}")


if __name__ == "__main__":
    check_fibres()
    check_prefixes()
