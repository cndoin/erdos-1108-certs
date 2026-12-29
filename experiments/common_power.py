"""Check completions, quotients and the count of comparable factorial products."""
from math import factorial, prod
from bisect import bisect_left


def require(test):
    if not test:
        raise ArithmeticError("common divisor check failed")


def orders(n):
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


def values():
    count = 0
    for a in range(1, 151):
        for q in range(2, 11):
            pp = dict(orders(a))
            for i in range(1, 50):
                M = prod(p**min(q*e, (i*p) % (q*e+1)) for p, e in pp.items())
                r = prod(p**((e+q-1)//q) for p, e in orders(M))
                require(a % r == 0 and M*(prod(p**((-e) % q) for p, e in orders(M))) == r**q)
                require((r**q)*(a//r)**q == a**q)
                B = M*prod(p**max(0, q-e) for p, e in orders(M))
                P = prod(p for p in pp if M % p)
                require(a**q % (B*P**q) == 0)
                count += 1
    return count


def offsets():
    count = 0
    for n in (50, 100, 150, 200):
        facts = [factorial(i) for i in range(n+1)]
        for r in range(6, n//3+1, 3):
            # Compare p!j! to h!l! over a short moving range.
            p = n-r
            for h in (n-r//2, n):
                seen = {}
                for j in range(n-2*r, n-r):
                    d = h-p
                    H = facts[p]*facts[j]
                    # Find every l with ratio in [1/3,3].
                    start = bisect_left(facts, (H+3*facts[h]-1)//(3*facts[h]))
                    for l in range(start, j+1):
                        if facts[h]*facts[l] > 3*H:
                            break
                        require(facts[h]*facts[l]*3 >= H)
                        b = j-l
                        seen.setdefault(b, []).append(j)
                        # All terms of both falling products lie in [l+1,n].
                        require((l+1)**b <= 3*n**d and (l+1)**d <= 3*n**b)
                        count += 1
                for b, js in seen.items():
                    if b == 0:
                        continue
                    span = max(js)-min(js)
                    # Each ratio step is at least 1+b/n.
                    require((n+b)**span <= 9*n**span)
    return count


if __name__ == "__main__":
    print("completion checks", values())
    print("comparable product pairs", offsets())
