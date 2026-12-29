"""Finite controls for small remaining roots. Integer arithmetic throughout."""
from itertools import combinations, product
from math import prod


def require(cond):
    if not cond:
        raise ArithmeticError("small scale control failed")


def pivots(D, k, t):
    S = {0}
    chosen = []
    for _ in range(k):
        require(len(D) > len(S)*(2*t+1))
        h = next(h for h in D if all(abs(h-s) > t for s in S))
        S = {s+sign*h for s in S for sign in (-1, 0, 1)}
        chosen.append(h)
    for signs in product((-1, 0, 1), repeat=k):
        if any(signs):
            require(abs(sum(s*h for s, h in zip(signs, chosen))) > t)
    return chosen


def falling(n, h):
    return prod(range(n-h+1, n+1))


def expansion(n, h, j):
    # j is the deficit of the lower digit, a=h+j.
    num = falling(n, h+j)
    den = falling(n, h)*falling(n, j)
    require(num*falling(n, h) == den*falling(n-j, h))
    # 1-h*j/n is the linear approximation. Check the two inclusion-exclusion bounds.
    err = n*num - (n-h*j)*den
    require(0 <= 2*(n-1)*err <= den*h*(h-1)*j*(j-1))
    return (err > 0) - (err < 0)


def check_affine():
    n, hs, t = 20011, pivots(range(20, 80), 3, 2), 2
    count = 0
    for q, c, signs in product((2, 3, 5, n**10), range(-3, 4),
                               product((-1, 0, 1), repeat=3)):
        if not any(signs):
            continue
        A = -(q-1)*sum(s*h for s, h in zip(signs, hs))
        B = q*n*c + (q-1)*sum(s*(n+h*h) for s, h in zip(signs, hs))
        require(2*abs(A) >= q*t)
        for r in (0, 3, 70, 750, 5000):
            hits = [a for a in range(200) if abs(A*a+B) <= q*r]
            if hits:
                require((hits[-1]-hits[0])*t <= 4*r)
                count += 1
    require(count > 0)
    return count


def main():
    families = 0
    for D in combinations(range(1, 14), 10):
        pivots(D, 2, 1)
        pivots(D, 3, 0)
        families += 1
    pivots(range(4000, 10000, 2), 6, 5)
    signs = [expansion(n, h, j) for n in (151, 2003, 500003, 10**20+39)
             for h in range(1, 20) for j in range(1, 29)]
    require(set(signs) == {0, 1})
    print(f"families={families} products={len(signs)} affine_hits={check_affine()}")


if __name__ == "__main__":
    main()
