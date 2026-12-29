"""Independent prime-product check for powerful sums of at most four factorials.

Run with Python, NumPy and Numba. See docs/FOUR_TERM_PRIME_PRODUCT.md.
"""
import json
import math
from fractions import Fraction as F

import numpy as np
from numba import njit


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def constants():
    # Multiply each margin by the stated power of L. The negative
    # contributions decrease with L, so evaluate at its lower bound.
    delta = F(1, 100000)
    require(F(2*21**2, 10**9) < delta, "log 4")
    for L, k, E, a, b, c in [
            (20, 2, F(50,1000), F(20,1000), F(150,1000), F(360,1000)),
            (100, 3, F(51,1000), F(104,1000), F(216,1000), F(450,1000))]:
        def lower(z, power):
            return z/2 - (1 + z/(2*L**power))*E/L**(k-power)

        if k == 2:
            require(F(100,5000) <= a, "first prime")
        else:
            require(lower(a,3) > 0, "first weight")
        mult = 1 + F(2,L)
        require(lower(b,2) > a*mult + delta, "second weight")
        require(lower(c,1) > b*mult + delta, "third weight")
        require(lower(F(1),0) > c*mult + delta, "fourth weight")


def primes(top):
    odds = np.ones((top+1)//2, np.bool_)
    odds[0] = False
    for p in range(3, math.isqrt(top)+1, 2):
        if odds[p//2]:
            odds[p*p//2::p] = False
    return 2*np.flatnonzero(odds).astype(np.int32)+1


@njit
def witness(ps, i, m, b, c, d):
    # Zero arguments denote absent terms.
    while i < len(ps) and ps[i] <= m:
        p = np.int64(ps[i])
        prod = 1
        val = 1
        for t in range(m+1, max(b,c,d)+1):
            prod = (prod*t) % p
            if t == b or t == c or t == d:
                val += prod
        if val % p:
            return p
        i += 1
    return 0


@njit
def direct(ps, i, left, right):
    total = 0
    for m in range(left, right+1):
        # Cache n!/m! mod the first prime. For n >= 2*first it vanishes.
        first = np.int64(ps[i])
        r = np.empty(2*first-m, dtype=np.int64)
        r[0] = 1
        for j in range(1, len(r)):
            r[j] = (r[j-1]*(m+j)) % first
        for b in range(m+1, 2*first):
            u = 1 + r[b-m]
            p = first if u % first else witness(ps, i+1, m, b, 0, 0)
            if p == 0:
                raise ArithmeticError("unresolved pair")
            total += 1
            for c in range(b+1, 2*p):
                v = u + (r[c-m] if c < 2*first else 0)
                q = first if v % first else witness(ps, i+1, m, b, c, 0)
                if q == 0:
                    raise ArithmeticError("unresolved triple")
                total += 1
                for d in range(c+1, 2*q):
                    w = v + (r[d-m] if d < 2*first else 0)
                    if w % first == 0 and witness(ps, i+1, m, b, c, d) == 0:
                        raise ArithmeticError("unresolved quadruple")
                    total += 1
    return total


@njit
def advance(ps, i, k, left):
    if k >= len(ps) or ps[k] > left:
        return len(ps)
    d = 2*np.int64(ps[k]) - 1 - left
    h = 9 if left >= 2000001 else 4
    return i + ((h+1)*d + h-1)//h


@njit
def refine(ps, i, left, right):
    # Bound n3 for every possible (m,n2) in this group.
    p = np.int64(ps[i])
    rank = 1
    pairs = 0
    exceptions = 0
    for m in range(left, right+1):
        prod = 1
        for b in range(m+1, 2*p):
            pairs += 1
            prod = (prod*b) % p
            if prod != p-1:
                continue
            exceptions += 1
            k = i+1
            while k < len(ps) and ps[k] <= left:
                q = np.int64(ps[k])
                x = 1
                for t in range(m+1, b+1):
                    x = (x*t) % q
                if x != q-1:
                    rank = max(rank, k-i+1)
                    break
                k += 1
            else:
                return 0, pairs, exceptions
    return rank, pairs, exceptions


@njit
def test(ps, lo, hi):
    misses = ranges = largest = top = covered = 0
    refined = exceptions = max_rank = fallback = visits = 0
    for i in range(1,len(ps)):
        left = max(lo,2*np.int64(ps[i-1]))
        right = min(hi,2*np.int64(ps[i])-1)
        if right < lo:
            continue
        if left > hi:
            break
        if left != lo+covered or right < left or ps[i]>left:
            raise ValueError("range coverage or first prime")
        ranges += 1
        covered += right-left+1
        k = i
        for j in range(3):
            k = advance(ps, i, k, left)
        if k < len(ps) and ps[k] <= left:
            continue
        misses += right-left+1
        largest = right
        top += 1
        rank, pairs, special = refine(ps, i, left, right)
        max_rank = max(max_rank, rank)
        refined += pairs
        exceptions += special
        if rank == 0:
            raise ArithmeticError("pair refinement")
        k = advance(ps, i, i+rank-1, left)
        k = advance(ps, i, k, left)
        if k >= len(ps) or ps[k] > left:
            fallback += 1
            visits += direct(ps, i, left, right)
    return (ranges, covered, misses, top, largest, refined, exceptions,
            max_rank, fallback, visits)


def main():
    constants()
    ps = primes(10**9)
    require((len(ps), ps[-1]) == (50847533, 999999937), "prime sieve")
    fields = ("groups", "minima", "refined_minima", "refined_groups",
              "largest_refined_minimum", "pairs", "first_prime_divides",
              "max_rank", "direct_groups", "direct_visits")
    for lo, hi in [(1001, 2000000), (2000001, 10**9)]:
        require(lo > 2*4**(9 if lo == 2000001 else 4), "prime product")
        result = dict(zip(fields, test(ps, lo, hi), strict=True))
        require(result["minima"] == hi-lo+1, "incomplete")
        print(json.dumps(dict(lo=lo, hi=hi, **result)), flush=True)


if __name__ == "__main__":
    main()
