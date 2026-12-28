"""Independent, full interval verification of the d=143 weighted-sum gaps."""
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
from sys import argv

Y, REM = divmod(sum(map(factorial, (14,17,24,143))), 959920164403200)
H = 21*10**12
GAPS = {(2,3):10**30, (2,5):2*10**23, (2,7):4*10**19, (3,4):2*10**23,
        (3,5):16*10**20, (3,7):18*10**17, (4,5):36*10**18}
BASE = (256,81,125,49,11)
P = prod(BASE)
PRIMES = [p for p in range(13,600) if all(p%i for i in range(2,isqrt(p)+1))]
HEAD = 'm,n,z,through11,through97,through157,through599'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def midpoint(m,n):
    k = m+n
    target = k**k*Y
    lo, hi = 0, 1 << ((target.bit_length()+k-1)//k)
    while hi-lo > 1:
        t = (lo+hi)//2
        if t**k < target:
            lo = t
        else:
            hi = t
    z = lo
    require(z**k < target < (z+1)**k, 'fifth or higher root')
    c = [sum(comb(m,i)*n**i*comb(n,j-i)*(-m)**(j-i)
             for i in range(max(j-n,0),min(j,m)+1)) for j in range(k+1)]
    require(c[:3]==[1,0,-m*n*k//2], 'expansion')
    if k==5:
        require(c==[1,0,-15,10,60,-72], 'quintic')
    R, V = GAPS[m,n], z+H
    error = sum(abs(c[j])*R**j*z**(k-j) for j in range(2,k+1))
    require((V**k-target)*z**(k-2) > V**(k-2)*error, ('gap',m,n))
    return z


def allowed(m,n,z,q):
    require(gcd(Y,q)==1, 'nonunit')
    u = pow(m,-1,n)
    v = (1-m*u)//n
    a, b = m*pow(Y,u,q), n*pow(Y,v,q)
    return {(a*pow(t,n,q)+b*pow(t,-m,q)-z)%q
            for t in range(1,q) if gcd(t,q)==1}


def representatives(local):
    # Representatives in [1,P]. The last step is streamed.
    def extend(i,step,r):
        if i==len(BASE):
            yield r
            return
        p = BASE[i]
        inv = pow(step,-1,p)
        for a in local[p]:
            yield from extend(i+1,step*p,r+step*((a-r)*inv%p))
    yield from extend(0,1,1)


def masks(p,good,length):
    # Bit j stands for r+j*P, with r in the row indexed by r mod p.
    copies = ((1 << (((length+p-1)//p)*p))-1)//((1<<p)-1)
    return tuple(copies*sum(1<<j for j in range(p) if (r+j*P)%p in good)
                 for r in range(p))


def measure(m,n,limit):
    z = midpoint(m,n)
    local = {p:allowed(m,n,z,p) for p in [*BASE,*PRIMES]}
    full,extra = divmod(limit,P)
    low = (1<<full)-1
    high = (low<<1)|1
    first = sorted((p for p in PRIMES if p<=97),key=lambda p:len(local[p])/p)
    batch = [(p,masks(p,local[p],full+1)) for p in first]
    middle = [p for p in PRIMES if 97<p<=157]
    last = [p for p in PRIMES if p>157]
    rows = initial = count = passed = hits = 0
    for r in representatives(local):
        rows += 1
        initial += full+(r<=extra)
        bits = high if r<=extra else low
        for p,table in batch:
            bits &= table[r%p]
            if not bits:
                break
        count += bits.bit_count()
        while bits:
            bit = bits & -bits
            h = r+P*(bit.bit_length()-1)
            bits ^= bit
            require(1<=h<=limit,'translation')
            if all(h%p in local[p] for p in middle):
                passed += 1
                if all(h%p in local[p] for p in last):
                    hits += 1
    require(rows==prod(len(local[p]) for p in BASE),'CRT row count')
    return m,n,z,initial,count,passed,hits


def main():
    require(REM==0 and len(argv)<=2,'optional C++ result path')
    lines = [HEAD]
    print(HEAD,flush=True)
    for m,n in GAPS:
        row = measure(m,n,H)
        print(*row,sep=',',flush=True)
        require(row[-1]==0 and row[-3]>0, 'survivor or empty control')
        lines.append(','.join(map(str,row)))
    for path in [Path(__file__).with_suffix('.csv'),*map(Path,argv[1:])]:
        require(path.read_text().splitlines()==lines,('output',path))


if __name__=='__main__':
    main()
