"""Check the sparse-prefix parameters and actual weighted fibres exactly."""
from fractions import Fraction as Q
from collections import defaultdict
from math import factorial


def need(ok):
    if not ok:
        raise ArithmeticError("sparse code check failed")


# Upper endpoint in sigma, upper bound for A on that row.
ENVELOPE = [(Q(4, 5), Q(30, 13)), (Q(7, 8), Q(15, 8)),
            (Q(9, 10), Q(12, 7)), (Q(23, 25), Q(3, 2)),
            (Q(47, 50), Q(27, 20)), (Q(19, 20), Q(6, 5)),
            (Q(23, 24), Q(11, 10))]
CHOICES = [("0.14", "0.003"), ("0.20", "0.030"), ("0.25", "0.050"),
           ("0.30", "0.075"), ("0.35", "0.088"), ("0.40", "0.097"),
           ("0.42", "0.114"), ("0.44", "0.118")]


def constants():
    for a, b in CHOICES:
        theta, c = Q(a), Q(b)
        candidates = [(1-s)*(2-(1-theta)*u) for s, u in ENVELOPE
                      if u*(1-theta) >= 1]
        need(0 < c < min(theta, 1-2*theta, *candidates))
        print(f"theta={a}, gain={b}, range={float(1-theta-c):.3f}")


def check_block(p, length):
    # Use the last two positions too. Their residues are negatives.
    t = 2*p
    by_weight = {}
    for i in range(t-length, t):
        w = (factorial(i)//p) % p
        need(w != 0)
        by_weight.setdefault(w, i)
    weights = list(by_weight)
    fibres = defaultdict(dict)
    for mask in range(1, 1 << len(weights)):
        a = sum(w for i, w in enumerate(weights) if (mask >> i) & 1) % p
        enc = mask & (mask-1)
        need(enc not in fibres[a])
        fibres[a][enc] = mask
    for a, row in fibres.items():
        for code, mask in row.items():
            delta = (a - sum(w for i, w in enumerate(weights) if (code >> i) & 1)) % p
            need((code | (1 << weights.index(delta))) == mask)
        for z in (Q(1, 10), Q(2, 3), Q(1), Q(3, 2)):
            value = int(a == 0)+sum(z**mask.bit_count() for mask in row.values())
            need(value <= 1 + z*(1+z)**len(weights))
    return length-len(weights), sum(map(len, fibres.values()))


if __name__ == "__main__":
    constants()
    dropped = count = 0
    for prime in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        for d in range(1, min(12, prime-1)+1):
            removed, tested = check_block(prime, d)
            dropped += removed
            count += tested
    need(dropped > 0)
    print(f"removed duplicate sites={dropped}, decoded nonempty words={count}")
