"""Square minima through 10^9. Retain prime divisors only at odd numbers.

The modular prefix proof in square_minimum.py applies verbatim.
The stored divisors are at most floor(sqrt(10^9 + 10)) < 65536.
"""
import numpy as np
from numba import njit, prange
from math import isqrt
from square_minimum import LAST, BLOCK, close, forbidden, require, divisors, sweep

LIMIT = 10**9


@njit
def odd_divisors(n):
    sp = np.zeros(n//2 + 1, np.uint16)
    p = 3
    while p*p <= n:
        if not sp[p//2]:
            for j in range(p*p//2, n//2+1, p):
                sp[j] = p
        p += 2
    return sp


@njit(parallel=True)
def band(sp, table, base, size):
    fail = np.zeros(size, np.uint8)
    for j in prange(size):
        m = base + np.int64(j) + 1
        for t in range(1, LAST+1):
            if t == 2:
                continue
            v = m+t
            while v > 1:
                p = np.int64(2)
                if v % 2:
                    p = np.int64(sp[v//2])
                    if not p:
                        p = v
                if p <= m and (p >= table.shape[1] or not table[t, p]):
                    u, e = m, 0
                    while u:
                        u //= p
                        e += u
                    if e % 2:
                        fail[j] = t
                        break
                while v % p == 0:
                    v //= p
            if fail[j]:
                break
    return fail


def main():
    require(LIMIT % BLOCK == 0 and isqrt(LIMIT+LAST) < 65536, "storage")
    table = forbidden()
    sp = odd_divisors(LIMIT+LAST)
    first = band(sp, table, 0, BLOCK)
    ref = sweep(divisors(BLOCK+LAST), table, BLOCK)[1:]
    require(np.array_equal(first, ref), "independent first million")
    require(not first[0] and not first[3], "positive controls")
    print("lo,hi,odd_order,remaining,deepest", flush=True)
    for b in range(0, LIMIT, BLOCK):
        f = first if b == 0 else band(sp, table, b, BLOCK)
        extra = np.flatnonzero(f == 0) + (b+1)
        depths = [close(int(m)) for m in extra if m not in (1, 4)]
        require(len(depths) == len(extra)-(2 if b == 0 else 0), "coverage")
        print(b+1, b+BLOCK, BLOCK-len(extra), len(extra), max(depths, default=0),
              sep=",", flush=True)


if __name__ == "__main__":
    main()
