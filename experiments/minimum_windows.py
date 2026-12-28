"""Verify the remaining least indices. Reproduce the full sieve with C++."""
from collections import Counter
from csv import reader
from hashlib import sha256
from math import factorial, gcd
from pathlib import Path
from sys import argv

ROOT = Path(__file__).resolve().parent
FILES = ['minimum_windows.csv','minimum_left.csv']
HASHES = ['0c8f4dc1daea6dc66d91a0d9dfc7f2c32549ba184caf0b26ef849a2af61ef16a','6a9083279e63c8e484793862565842f3e45739f503640e60407ea529ec5bf90c']
N = 10**9


def require(b, what):
    if not b:
        raise ValueError(what)


def factors(x):
    d = 2
    while d*d <= x:
        if x%d == 0:
            yield d
            while x%d == 0:
                x //= d
        d += 1 if d==2 else 2
    if x>1:
        yield x


def legendre(n,p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def valuation(n,p):
    e = 0
    while n%p == 0:
        n //= p
        e += 1
    return e


def possible(m, q, moduli):
    # S/m! = q modulo R. Only use primes p where v_p(q)<v_p(R).
    g = 0
    locked = []
    for p,j in moduli.items():
        f = valuation(q,p)
        if f<j:
            e = legendre(m,p)+f
            g = gcd(g,e)
            if g==1:
                return False
            locked.append((p,e))
    if g==0 or m>24:
        return True
    # For small m also test the unit modulo p for each prime exponent k.
    # A failure is decisive. Passing this necessary test is inconclusive.
    s = factorial(m)*q
    for k in factors(g):
        if all(pow(s//p**e,(p-1)//gcd(k,p-1),p)==1 for p,e in locked):
            return True
    return False


def close(m,cap=22):
    # q is the chosen prefix divided by m!. Both choices are kept unless
    # impossible even with an arbitrary multiple of the next factorial.
    moduli = {}
    r = 1
    choices = [1]
    for t in range(1,cap+1):
        r *= m+t
        for p in factors(m+t):
            moduli[p] = valuation(r,p)
        good = [q for q in choices if possible(m,q,moduli)]
        if not good:
            return t
        choices = good+[q+r for q in good]
    raise ValueError(('inconclusive',m,len(good)))


def verify(paths):
    with paths[0].open() as f:
        data = reader(f)
        require(next(data)==['first','last','order_one','gcd_one','remaining'],'sieve header')
        blocks = [tuple(map(int,r)) for r in data]
    with paths[1].open() as f:
        data = reader(f)
        require(next(data)==['minimum','gcd'],'residual header')
        extra = [tuple(map(int,r)) for r in data]
    require(len(blocks)==1000,'coverage')
    minima = [m for m,g in extra]
    require(minima==sorted(set(minima)) and all(1<=m<=N and g!=1 and g>=0 for m,g in extra),
            'residual order')
    histogram = Counter((m-1)//10**6 for m in minima)
    for i,(a,b,c,d,e) in enumerate(blocks):
        require((a,b)==(10**6*i+1,10**6*(i+1)) and c>0 and d>0 and
                c+d+e==10**6 and e==histogram[i],('block',i))
    require([sha256(p.read_bytes()).hexdigest() for p in paths]==HASHES,'digests')
    require({1,2,4}<=set(minima),'positive controls absent')
    require(factorial(1)+factorial(2)+factorial(3)==3**2 and
            factorial(2)+factorial(3)==2**3 and factorial(4)+factorial(5)==12**2,'examples')
    counts=Counter(close(m) for m in minima if m not in {1,2,4})
    print('Order one, gcd one, residual:',*[sum(row[i] for row in blocks) for i in (2,3,4)])
    print('Closed by prefix length:',sorted(counts.items()))
    print('Possible minima for perfect powers through',N,'are exactly 1, 2, 4')


if __name__=='__main__':
    require(len(argv) in (1,3),'optional paths to both C++ outputs')
    paths=[ROOT/f for f in FILES]
    verify(paths)
    if len(argv)==3:
        for p,q in zip(paths,argv[1:]):
            require(p.read_bytes()==Path(q).read_bytes(),('replay',p))
        print('Both C++ outputs matched')
    else:
        print('Archive and residual check only. Replay the C++ sieve separately.')
