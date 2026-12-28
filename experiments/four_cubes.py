"""Small c by exact roots, and coverage checks for both large-c sweeps."""
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
from sys import argv

ARCHIVE = Path(__file__).with_suffix('.csv')
DIGEST = '3438cdff20e4d4c10c3ab5796ed572f6034540f642f90752769289bbc46b5688'


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))


def exclude_cube(s):
    a,b = 0,1<<((s.bit_length()+2)//3)
    while b-a>1:
        m = (a+b)//2
        if m**3<s:
            a = m
        else:
            b = m
    require(a**3<s<b**3,'cube found')


def small():
    facts = [factorial(i) for i in range(314)]
    tested = 0
    for c in range(6,256):
        x = 8+facts[c]
        # Direct lookup in all cubes, even at nonunits.
        p = next(q for q in range(c+1,314) if prime(q) and
                 x%q not in {pow(i,3,q) for i in range(q)})
        require(p%3==1 and pow(x,(p-1)//3,p) not in (0,1),'noncube')
        for d in range(c+1,p):
            exclude_cube(x+facts[d])
            tested += 1
    require(tested==2625,'small pairs')


def controls():
    # Spot check the lower-weight inequality at the first 100 c of
    # the large computation using actual factorials and full valuations.
    for c in range(256,356):
        f = factorial(c)
        p = next(q for q in range(c+1,c+4097) if q%3==1 and prime(q)
                 and pow(f+8,(q-1)//3,q) not in (0,1))
        w = 0
        v = 1
        for q in range(2,c+1):
            if q%3==1 or not prime(q):
                continue
            a = c
            while a:
                a //= q
                w += (q.bit_length()-1)*a
                v *= q**a
        require(v%24==0 and v>=2**w and 3*(w-5)>(p-1)*(p-1).bit_length(),'weight')
        require((v//24)**3>factorial(p-1),'exact size')


def verify(replays):
    raw = ARCHIVE.read_bytes()
    require(sha256(raw).hexdigest()==DIGEST,'digest')
    for path in replays:
        require(Path(path).read_bytes()==raw,('different sweep',path))
    head,*lines = raw.decode('ascii').splitlines()
    require(head=='first,last,sum_gap,max_gap,min_margin' and len(lines)==100,'rows')
    counts = [tuple(map(int,s.split(','))) for s in lines]
    for i,(a,b,s,h,t) in enumerate(counts):
        require(a==max(256,i*10**6+1) and b==(i+1)*10**6,'coverage')
        require(0<h<=4096 and t>0 and b-a+1<=s<=h*(b-a+1),'summary')
    require(sum(r[2] for r in counts)==4736758527 and max(r[3] for r in counts)==829
            and min(r[4] for r in counts)==447,'combined checks')


if __name__=='__main__':
    require(len(argv) in (1,3),'optional paths to both sweeps')
    small()
    controls()
    verify(argv[1:])
    print('Both outputs matched' if len(argv)==3 else 'Archive only. Run both sweeps separately.')
    print('2625 small pairs. Every third index 6 through 10^8, all larger fourth indices.')
