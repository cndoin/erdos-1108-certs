"""Check the inner-order reduction and the count of signed congruences."""
from math import factorial, gcd


def check(cond):
    if not cond:
        raise ArithmeticError("inner-order control failed")


def order(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def levels():
    facts = [factorial(i) for i in range(301)]
    total = hits = 0
    for p in range(2, 301):
        if any(p % d == 0 for d in range(2, p)):
            continue
        seen = {}
        for m in range(301):
            a = m//p
            v, b = order(facts[m], p), order(facts[a], p)
            check(v == a+b)
            check(seen.setdefault(v, a) == a)
            total += 1
            if a == 0:
                continue
            h = (a+1)*p-m
            for k in range(2, 45):
                if v % k != 0:
                    continue
                for r in (m % k, m % k-k):
                    s = r+h
                    check((p*(1-b)-s) % k == 0)
                    check((a+b) % k == 0)
                    check(b*p*(p-1) <= m)
                    check(b or (a >= k and p > k))
                    hits += 1
    return total, hits


def linear():
    # Compare a count on a complete period to the signed gcd formula.
    count = 0
    for k in range(2, 70):
        for c in range(-60, 61):
            g = gcd(c, k)
            freq = [0]*k
            for x in range(k):
                freq[(x*c) % k] += 1
            for H in (1, 3, 8, 25):
                hits = sum(freq[s % k] for s in range(-H, H+1) if s)
                check(hits == 2*(H//g)*g <= 2*H)
                count += 1
    return count


if __name__ == "__main__":
    print("orders and signed residues", levels())
    print("complete-period checks", linear())
