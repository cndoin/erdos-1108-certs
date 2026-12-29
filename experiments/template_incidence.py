"""Exact finite check of the signed template incidence count."""
from itertools import product
from math import factorial


def require(test):
    if not test:
        raise ArithmeticError("template incidence mismatch")


def residue(word, h):
    return sum(w*(-1)**i*factorial(h-1)//factorial(h-1-i)
               for i, w in enumerate(word[:h]))


def run():
    H, lo, hi = 8, 16, 80
    primes = [p for p in range(2, hi+1)
              if all(p % d for d in range(2, p))]
    fac = [factorial(i) for i in range(hi+H+1)]
    pairs = {(h, p) for p in primes for h in range(3, H+1)
             if lo <= 2*p-h < hi}
    tests = starts = 0
    table = {x: [] for x in range(lo, hi)}
    for h, p in pairs:
        table[2*p-h].append(p)
    require(residue((1, 1), 2) == 0)
    for rest in product((-1, 0, 1), repeat=H-1):
        word = (1,)+rest
        values = {h: residue(word, h) for h in range(3, H+1)}
        for h, v in values.items():
            require(v != 0 and (v-1) % (h-1) == 0)
        allowed = {(h, p) for h, p in pairs if values[h] % p == 0}
        for h, p in pairs:
            x = 2*p-h
            literal = sum(w*fac[x+i] for i, w in enumerate(word))
            require((literal % (p*p) == 0) == ((h, p) in allowed))
            tests += 1
        for k in (1, 2, 3):
            survivors = [x for x, ps in table.items()
                         if len(ps) >= k and all((2*p-x, p) in allowed for p in ps)]
            require(k*len(survivors) <= len(allowed))
            starts += len(survivors)
    require(starts > 0)
    print(f"signed words={3**(H-1)}, comparisons={tests}, surviving (word,start,k)={starts}")


if __name__ == "__main__":
    run()
