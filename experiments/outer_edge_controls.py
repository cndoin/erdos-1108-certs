"""Check the endpoint congruence on small Newton polygons, including six terms."""
from itertools import combinations, product


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def edges(xs, vs):
    i = 0
    while i < len(xs)-1:
        j = i+1
        for t in range(j+1, len(xs)):
            if (vs[t]-vs[i])*(xs[j]-xs[i]) <= (vs[j]-vs[i])*(xs[t]-xs[i]):
                j = t
        yield [r for r in range(i, j+1)
               if (vs[r]-vs[i])*(xs[j]-xs[i]) == (vs[j]-vs[i])*(xs[r]-xs[i])]
        i = j


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def divmod_poly(f, g, p):
    f = f.copy()
    q = [0]*max(0, len(f)-len(g)+1)
    while len(f) >= len(g):
        i = len(f)-len(g)
        q[i] = f[-1]*pow(g[-1], -1, p) % p
        for j, x in enumerate(g):
            f[i+j] = (f[i+j]-q[i]*x) % p
        trim(f)
    return trim(q), f


def gcd_poly(f, g, p):
    while g:
        f, g = g, divmod_poly(f, g, p)[1]
    return f


def simple_count(f, p):
    derivative = trim([i*x % p for i, x in enumerate(f)][1:])
    repeated = gcd_poly(f, derivative, p)
    distinct, rem = divmod_poly(f, repeated, p)
    require(not rem, "gcd")
    return len(distinct)-len(gcd_poly(distinct, repeated, p))


def test_edges():
    count = two = 0
    for size in range(2, 6):
        for xs in combinations(range(10), size):
            if xs[0] != 0:
                continue
            n = xs[-1]
            gap = min(b-a for a, b in zip(xs, xs[1:]))
            for mid in product(range(-2, 5), repeat=size-2):
                for sign in (-1, 0, 1):
                    vs = (0,) + mid + (1+2*n*sign,)
                    faces = list(edges(xs, vs))
                    two += all(len(face) >= 3 for face in faces)
                    total = 0
                    for face in faces:
                        a = xs[face[0]]
                        f = [0]*(xs[face[-1]]-a+1)
                        for i in face:
                            f[xs[i]-a] = (xs[i]*xs[i]+1) % 11
                        total += simple_count(f, 11)
                    require(total >= gap, (xs, vs, total, faces))
                    count += 1
    require(two > 0, "need a two-trinomial polygon")
    return count, two


def six():
    # Product (1+X)^2 (1+p^7 X)^3 has degree 5 and endpoint rise 21.
    p = 7
    f = [1]
    for a in (1, 1, p**7, p**7, p**7):
        f = [x+y for x, y in zip(f+[0], [0]+[a*t for t in f])]
    require(len(f) == 6 and all(f), f)
    vs = [sum(x % (p**j) == 0 for j in range(1, 23)) for x in f]
    require(vs == [0, 0, 0, 7, 14, 21] and vs[-1] % 10 == 1, vs)
    require(list(edges(list(range(6)), vs)) == [[0, 1, 2], [2, 3, 4, 5]], vs)
    for prime in (11, 13, 17, 19, 23):
        require(simple_count([x % prime for x in f], prime) == 0, prime)


if __name__ == "__main__":
    total, pairs = test_edges()
    six()
    print(f"PASS: {total} polygons, {pairs} two-trinomial cases, six-term counterexample")
