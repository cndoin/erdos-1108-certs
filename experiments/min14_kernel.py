"""Independent bit-mask replay of the squarefree kernel bound. Python 3.10+."""
from math import factorial, gcd, isqrt, prod
OPEN = (89, 117, 129, 132, 142, 143, 149, 172, 173, 181, 185, 200, 210, 230, 232, 261, 272)

LIMIT = 10**13
D = 959920164403200
C = 646354171
PRIMES = [p for p in range(3, 90, 2) if all(p%i for i in range(2, isqrt(p)+1))]
STEP = 8 * prod(p for p in PRIMES if p <= 29)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def allowed(p, v):
    return pow(v*C, (p-1)//2, p) == 1


def classes():
    # Reversed prime order compared with the C++ program.
    step = 8
    values = [3]
    for p in reversed(PRIMES):
        if p > 29:
            continue
        good = [v for v in range(p) if allowed(p, v)]
        inv = pow(step, -1, p)
        offsets = [[step*((v-r)*inv % p) for v in good] for r in range(p)]
        values = [v+t for v in values for t in offsets[v%p]]
        step *= p
    require(step == STEP, 'period')
    return values


def verify(indices=OPEN):
    require(sum(factorial(i) for i in (14,17,24)) == D*C, 'prefix')
    values = []
    for d in indices:
        r, rem = divmod(factorial(d) + D*C, D)
        require(not rem and gcd(r,D)==1 and r%8==3, d)
        require(all(r%p == C%p != 0 for p in PRIMES), d)
        values.append(r)
    masks = []
    for p in PRIMES:
        if p <= 29:
            continue
        masks.append((p, [sum(1 << i for i in range(LIMIT//STEP+1)
                              if allowed(p, j+i*STEP)) for j in range(p)]))
    count = 0
    for v in classes():
        bits = (1 << ((LIMIT-v)//STEP+1))-1
        for p, table in masks:
            bits &= table[v%p]
            if not bits:
                break
        while bits:
            k = bits.bit_length()-1
            bits ^= 1 << k
            b = v+k*STEP
            count += 1
            cube = b**3
            require(all(r%cube for r in values), b)
    print('Limit', LIMIT, 'indices', len(indices), 'cube checks per index', count)


if __name__ == '__main__':
    verify()
