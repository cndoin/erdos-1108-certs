"""Check the arithmetic of simultaneous order-one primes at a cut."""
from math import factorial, gcd, prod


def check(test):
    if not test:
        raise ArithmeticError("cut support check failed")


def primes(x):
    out = set()
    d = 2
    while d*d <= x:
        if x % d == 0:
            out.add(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.add(x)
    return out


def simple(x, S):
    return prod(p for p in primes(x)-S if x % (p*p))


def cases():
    cuts = nontrivial = 0
    # Cache the prime sets for all possible integer subwords.
    words = {mask: sum(factorial(i+1) for i in range(11) if mask >> i & 1)
             for mask in range(1 << 11)}
    support = {v: primes(v) for v in words.values()}
    for mask, F in words.items():
        I = [i for i in range(1, 12) if mask >> (i-1) & 1]
        for i, j in zip(I, I[1:]):
            A = words[mask % (1 << i)]
            B = F-A
            G = gcd(F, factorial(i))
            check(G == gcd(A, factorial(i)))
            check((A*B) % (G*factorial(j)) == 0)
            S = set(range(2, I[-1]+1)) | support[F]
            check(not ((support[A]-S) & (support[B]-S)))
            a, b = simple(A//G, S), simple(B//factorial(j), S)
            check(a == simple(A, S) and b == simple(B, S))
            both = prod(p for p in (support[A] | support[B])-S if (A*B) % (p*p))
            check(both == a*b and gcd(both, F) == 1)
            cuts += 1
            nontrivial += a > 1 and b > 1
    return cuts, nontrivial


if __name__ == "__main__":
    print("cuts and cuts with fresh primes on both sides", cases())
