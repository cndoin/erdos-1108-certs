"""Fourth powers at 143. Exact offset sweep using unit inverses."""
from math import gcd, isqrt, prod
from pathlib import Path
from sys import argv
from min14_rad3 import CASES, Y, require

RUNS = [
    (10**17,10**183,(16,9,25,7,11,19,23,29,41)),
    (10**15,10**190,(16,3,5,7,19,23,31,41,47)),
    (10**15,10**195,(8,3,5,7,17,19,23,37,47)),
]
HEADER='c,d,g,z,H,through47,through103,through163,through599'
PRIMES=[p for p in range(2,600) if all(p%i for i in range(2,isqrt(p)+1))]


def parameters(c,d,H,G):
    e,r=divmod(d,c*c)
    g=gcd(c*c,e)
    M=d*Y
    z=isqrt(4*M)//g
    require(r==0 and (g*z)**2<4*M<(g*(z+1))**2,'floor')
    require(G**2<g*g*(2*z+1)*H*(M-G),'gap bound')
    return c*c//g,e//g,g,z


def masks(q,S,P,n):
    block=((1<<(((n+q-1)//q)*q))-1)//((1<<q)-1)
    return [block*sum(1<<j for j in range(q) if (r+j*P)%q in S)
            for r in range(q)]


def scan(c,d,H,G,base):
    a,b,g,z=parameters(c,d,H,G)
    P=prod(base)
    rest=[p for p in PRIMES if P%p]
    allowed={}
    for q in (*base,*rest):
        require(gcd(q,Y)==1,q)
        allowed[q]={(a*i*i+b*Y*pow(i,-2,q)-z)%q for i in range(1,q) if gcd(i,q)==1}
    reps=[1]
    m=1
    for q in base:
        inv=pow(m,-1,q)
        reps=[r+m*((t-r)*inv%q) for r in reps for t in allowed[q]]
        m*=q
    require(m==P and len(set(reps))==prod(len(allowed[q]) for q in base),'CRT')
    n,left=divmod(H,P)
    initial=[(1<<n)-1,(1<<(n+1))-1]
    tables={q:masks(q,allowed[q],P,n+1) for q in rest if q<=103}
    first=[q for q in tables if q<=47]
    second=[q for q in tables if q>47]
    third=[q for q in rest if 103<q<=163]
    final=[q for q in rest if q>163]
    n47=n103=n163=hits=0
    for r in reps:
        require(1<=r<=P,'positive representatives')
        bits=initial[r<=left]
        for q in first:
            bits &= tables[q][r%q]
        n47+=bits.bit_count()
        for q in second:
            bits &= tables[q][r%q]
            if not bits:
                break
        n103+=bits.bit_count()
        while bits:
            j=bits.bit_length()-1
            bits ^= 1<<j
            h=r+j*P
            require(1<=h<=H,'offset')
            if all(h%q in allowed[q] for q in third):
                n163+=1
                hits+=all(h%q in allowed[q] for q in final)
    require(n47>n103>n163==hits==0,'trace counts')
    return ','.join(map(str,(c,d,g,z,H,n47,n103,n163,hits)))


if __name__=='__main__':
    require(len(argv)<=2,'optional C++ replay')
    lines=[HEADER]
    print(HEADER,flush=True)
    for (c,d,_),run in zip(CASES,RUNS):
        lines.append(scan(c,d,*run))
        print(lines[-1],flush=True)
    for path in [Path(__file__).with_suffix('.csv'),*map(Path,argv[1:])]:
        require(lines==path.read_text().splitlines(),path)
