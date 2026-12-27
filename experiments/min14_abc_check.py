"""Independent arithmetic replay of the conditional implications in the CSV.

Requires the kernel and roughness checks described in min14_abc.md.
Uses python-flint for perfect-power checks. No floating point operations.
"""
from csv import reader
from math import factorial, gcd, prod
from pathlib import Path

INDICES = [89,117,129,132,142,143,149,172,173,181,185,200,210,230,232,261,272]
DIV = 2**11 * 3**5 * 5**2 * 7**3 * 11**3 * 13**2
PREFIX = sum(factorial(n) for n in (14,17,24))
SMALL = [n for n in range(2,273) if all(n%i for i in range(2,n))]
# e > 2.718, by truncation after the sixth term.
if sum(720//factorial(i) for i in range(7))*1000 <= 2718*720:
    raise ValueError("invalid exponential bound")


def contradicts(r, d, k, y):
    # If E >= 10^y then N^2 <= A / 10^y.
    primes = [p for p in SMALL if p <= d]
    a = (prod(primes)*646354171)**2*r
    # Find an integer h with e^(2h) > A/10^y using integer comparisons.
    low, high = 0, 2048
    def upper(h):
        return 2718**(2*h)*10**y > a*1000**(2*h)
    if not upper(high):
        raise ValueError("log ceiling too low")
    while high-low>1:
        mid = (low+high)//2
        if upper(mid):
            high = mid
        else:
            low = mid
    # Verify the squared inequality for every possible omega, without
    # assuming monotonicity in omega or rounding a radical bound.
    return all(25*r*r*factorial(w)**2*10**y > 36*a*high**(2*w)
               for w in range(len(primes)+2+k+1))


def replay(path):
    with open(path, encoding='utf-8') as f:
        data = list(reader(f))[1:]
    if [int(row[0]) for row in data] != INDICES:
        raise ValueError('snapshot')
    for row in data:
        d,m,w,excluded = map(int,row[:4])
        r,rem = divmod(factorial(d)+PREFIX,DIV)
        from flint import fmpz
        if fmpz(r).is_perfect_power():
            raise ValueError(("power", d))
        if rem or PREFIX != 646354171*DIV or gcd(r,646354171*DIV)!=1:
            raise ValueError(d)
        if not 10**(18*m+13) <= r < 10**(18*(m+1)+13):
            raise ValueError(('count',d))
        if w != m+2+sum(p<=d for p in SMALL):
            raise ValueError(('omega',d))
        if excluded == 1:
            if not contradicts(r,d,m,13):
                raise ValueError(('contradiction',d))
        elif excluded == 0:
            minimum,y = map(int,row[4:])
            if minimum>2 and not contradicts(r,d,minimum-1,13):
                raise ValueError(('lower count',d))
            k = min(m,(len(str(r))-1-y)//18)
            if not contradicts(r,d,k,y):
                raise ValueError(('E',d))
        else:
            raise ValueError(row)
    print('Verified',len(data),'conditional implications')


if __name__ == '__main__':
    replay(Path(__file__).with_name('min14_abc.csv'))
