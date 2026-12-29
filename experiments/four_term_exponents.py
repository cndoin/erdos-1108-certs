"""Exact elimination of exponents in four-term sums with a large second index."""
from fractions import Fraction as F
from math import prod
from itertools import product


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def upper(k):
    return F(2000, max(92, 392-F(930,k)))


def prime_powers(alpha):
    # g(p^e) >= p^e/16 for p=2, p^e/9 for p=3 and p^e/4 for p>=5.
    # For k>=24 the spectral upper bound is at most upper(24).
    bound = max(F(24), 4*upper(24)/alpha)
    primes = []
    for p in range(2, int(bound)+1):
        if all(p % r for r,_ in primes):
            top = 1
            while True:
                power = top*p
                if p == 2:
                    val = F(power,16) if power >= 8 else F(0)
                elif p == 3:
                    val = F(power,9) if power >= 9 else F(0)
                else:
                    val = F(power*(p-3),2*(p-1))
                if val*alpha > upper(power):
                    break
                top = power
            primes.append((p,top))
    return [(p,t) for p,t in primes if t>1]


def test_one(factors, alpha):
    k = prod(x for _,x in factors)
    limit = upper(k)
    rows = []
    for p,power in factors:
        choices = [(power, F(1))]
        d = 1
        while d < power:
            choices.append((d, 1-F(1,d*(p-1))))
            d *= p
        rows.append(choices)
    for row in product(*rows):
        d = prod(v for v,w in row)
        delta = prod(w for v,w in row)
        if alpha*(k//d)*(delta-F(1,2)) > limit:
            return False
    return True


def enumerate_k(alpha):
    factors = prime_powers(alpha)
    survivors = []
    def visit(i, fs):
        if i == len(factors):
            if fs:
                survivors.append(prod(v for p,v in fs))
            return
        visit(i+1, fs)
        p,top = factors[i]
        t = p
        while t <= top:
            new = fs + [(p,t)]
            if not test_one(new, alpha):
                break
            visit(i+1,new)
            t *= p
    visit(0, [])
    return sorted(survivors)


# Second pass. Never prune the candidate tree by a composite divisor.
# Use integer comparisons and compute the numerator of the density by
# extracting the prime powers which are still missing from d.
def integer_replay(alpha):
    limit = int(max(24, 16*upper(24)/alpha))
    primes = [p for p in range(2, limit+1) if all(p%j for j in range(2,p))]
    def passes(k, d, u, v):
        return (alpha.numerator*(2*u-v)*max(92*k,392*k-930)
                <= 4000*alpha.denominator*d*v)

    def check(k, fs, j, d, u, v):
        if j == len(fs):
            return passes(k,d,u,v)
        p, power = fs[j]
        if not check(k,fs,j+1,d*power,u,v):
            return False
        t = 1
        while t < power:
            h = (p-1)*t
            if not check(k,fs,j+1,d*t,u*(h-1),v*h):
                return False
            t *= p
        return True

    # Check every prime power up to the universal limit, even following a failure.
    options = []
    for p in primes:
        t = p
        vals = [1]
        while t <= limit:
            if check(t,[(p,t)],0,1,1,1):
                vals.append(t)
            t *= p
        if len(vals)>1:
            options.append((p,vals))
    tested = 0
    survivors = []
    for row in product(*(vs for p,vs in options)):
        k = prod(row)
        if k == 1:
            continue
        fs = [(p,t) for (p,_),t in zip(options,row) if t>1]
        tested += 1
        if check(k,fs,0,1,1,1):
            survivors.append(k)
    return sorted(survivors), tested


expected = [
    (F(1),83,[26,39,192,264,432,1440,5040]),
    (F(3,4),106,[17,264,312,600,2160,2880,5040]),
    (F(1,2),166,[69,92,234,384,408,456,624,648,792,2640,2880,3600,4320,10080]),
    (F(1,3),236,[352,456,552,696,744,816,1224,1296,3600,4320,5760,6720,7920,9360,10080,15120])
]


def main():
    for alpha,total,maximal in expected:
        vals = enumerate_k(alpha)
        replay, count = integer_replay(alpha)
        require(vals == replay, "independent integer pass")
        require(len(vals) == total, "size")
        require([k for k in vals if all(j%k for j in vals if j>k)] == maximal, "maximal")
        require([k for k in range(2,max(vals)+1) if any(t%k==0 for t in maximal)] == vals,
                "divisor closure")
        print(alpha,count,total,maximal)


if __name__ == "__main__":
    main()
