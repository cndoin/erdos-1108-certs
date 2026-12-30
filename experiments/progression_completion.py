"""Exact completion of the coprime offset test for progressions of up to 19 weights."""
from functools import lru_cache
from math import gcd

MAX_K = 18


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def exceptions(k):
    """Enumerate every parameter tuple missed by both endpoint tests."""
    for r in range(1, k):
        if gcd(r, k) != 1:
            continue
        for u in range(1, k+1):
            for a in range(r*u-k, k+r, -k):
                if a > (k-r)*(k-u):
                    continue
                for d in range(1, (r*u-a)//k+1):
                    if gcd(a, d) != 1:
                        continue
                    for total in range(k+r, a, k):
                        yield k, a, d, total


@lru_cache(None)
def directions(k, a, d):
    """For each right endpoint return its integer floor prices from the left."""
    seen = set()
    out = []
    weights = range(a, a+k*d+1, d)
    for m in weights:
        for j in range(1, m+1):
            g = gcd(j, m)
            key = j//g, m//g
            if key not in seen:
                seen.add(key)
                out.append(tuple((x*j-1)//m for x in weights))
    return out


def dp(weights, prices, cap):
    """Count cheapest partitions. Retain a length when the winner is unique."""
    best = [None]*(cap+1)
    count = [0]*(cap+1)
    length = [0]*(cap+1)
    best[0], count[0] = 0, 1
    for x, price in zip(weights, prices):
        for y in range(x, cap+1):
            if count[y-x] == 0:
                continue
            value = best[y-x]+price
            if best[y] is None or value < best[y]:
                best[y] = value
                count[y] = count[y-x]
                length[y] = length[y-x]+1
            elif value == best[y]:
                count[y] += count[y-x]
    return best, count, length


def thresholds(k, a, d, totals):
    """Find witnesses applying to every sufficiently large maximal length."""
    out = {}
    weights = range(a, a+k*d+1, d)
    scores = set()
    for h in directions(k, a, d):
        price = tuple(a*t-h[0]*x for t, x in zip(h[1:], weights[1:]))
        if min(price) <= 0 or price in scores:
            continue
        scores.add(price)
        cap = k*(a-1)
        best, count, length = dp(range(1, k+1), price, cap)
        for total in totals:
            candidates = range(total, cap+1, a)
            y = min(candidates, key=best.__getitem__)
            if sum(count[z] for z in candidates if best[z] == best[y]) == 1:
                bound = length[y]+d*((y-total)//a)
                if total not in out or bound < out[total]:
                    out[total] = bound
        if all(out.get(s) == (s+k-1)//k for s in totals):
            break
    return out


def certify(k):
    cases = {}
    for _, a, d, total in exceptions(k):
        cases.setdefault((a, d), set()).add(total)
    short = targets = 0
    for (a, d), totals in sorted(cases.items()):
        bounds = thresholds(k, a, d, totals)
        for total in totals:
            check(total in bounds, k, a, d, total)
            targets += 1
            for size in range((total+k-1)//k, bounds[total]):
                v = a*size+d*total
                w = range(a, a+k*d+1, d)
                check(any(dp(w, h, v)[1][v] == 1 for h in directions(k, a, d)),
                      k, a, d, total, size)
                short += 1
    directions.cache_clear()
    return targets, short


def check_endpoints():
    first = last = 0
    for k in range(2, 29):
        for a in range(k+2, 4*k+16):
            for d in range(1, 9):
                if gcd(a, d) != 1:
                    continue
                for r in range(1, min(a-k, k)):
                    if gcd(r, k) != 1:
                        continue
                    x = (-pow(r, -1, k)) % k
                    b, c = a*x % k, a+k*d
                    u = k-b
                    if (k-r)*b < a:
                        den, phase = a, a*x//k
                        first += 1
                    elif r*u < c:
                        den, phase = c, (c*x+u)//k
                        last += 1
                    else:
                        check(a*a*16 < k**4 and d < k, k, a, d, r)
                        continue
                    num = phase * pow(d, -1, den) % den
                    h = [((a+i*d)*num-1)//den for i in range(k+1)]
                    p, f = h[0], d*num//den
                    check(h == [p+i*f+(i*x+k-1)//k for i in range(k+1)],
                          k, a, d, r, num, den)
                    # The total price differences are periodic up to translation.
                    check(k*(a*f-d*p)+a*x > 1, k, a, d, r)
    print("first and last weight directions", first, last)


if __name__ == "__main__":
    check_endpoints()
    for k in range(2, MAX_K+1):
        print(k, *certify(k), flush=True)
