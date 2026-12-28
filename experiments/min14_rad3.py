"""The cube of the radical at 143. Full Python interval check, optional C++ comparison."""
from math import factorial, gcd, isqrt, prod
from pathlib import Path
from sys import argv

D=959920164403200
S=sum(factorial(i) for i in (14,17,24,143))
Y,rem=divmod(S,D)
CASES=[(1,1,2*10**200),(5005,65**2*77**3,10**209),(30030,D,2*10**214)]
H=5*10**12
BASE=(32,9,5,7,13,19,23)
P=prod(BASE)
REST=[p for p in range(11,600) if p not in BASE and all(p%j for j in range(2,isqrt(p)+1))]
HEADER="c,d,g,z,limit,through23,through97,through157,through599"


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def root(n):
    a,b=0,1<<((n.bit_length()+2)//3)
    while b-a>1:
        t=(a+b)//2
        if t**3<=n:
            a=t
        else:
            b=t
    require(a**3<=n<(a+1)**3,'root')
    return a


def constants(c,d,delta):
    e,r=divmod(d,c*c)
    g=gcd(2*c,e)
    m=d*Y
    z=root(27*m)//g
    require(rem==r==0 and gcd(Y,D)==1 and (z*g)**3<27*m<((z+1)*g)**3,'scaling')
    a,b=root(m-delta),root(m+delta)+1
    require(a>0 and delta**2*(8*b+m//a**2)<=3*z*z*g**3*a**4*H,'gap')
    return 2*c//g,e//g,g,z


def local(q,a,b,z):
    require(gcd(q,Y)==1,q)
    return {(a*i+b*Y*pow(i,-2,q)-z)%q for i in range(1,q) if gcd(q,i)==1}


def representatives(allowed,i=0,s=1,r=1):
    if i==len(BASE):
        yield r
        return
    q=BASE[i]
    inv=pow(s,-1,q)
    for t in allowed[q]:
        yield from representatives(allowed,i+1,s*q,r+s*((t-r)*inv%q))


def masks(p,good,n):
    repeat=((1<<(((n+p-1)//p)*p))-1)//((1<<p)-1)
    return tuple(repeat*sum(1<<j for j in range(p) if (i+j*P)%p in good) for i in range(p))


def scan(c,d,delta):
    a,b,g,z=constants(c,d,delta)
    allowed={p:local(p,a,b,z) for p in (*BASE,*REST)}
    full,extra=divmod(H,P)
    init=[(1<<full)-1,(1<<(full+1))-1]
    tbl={p:masks(p,allowed[p],full+1) for p in REST if p<=97}
    batch=sorted((p for p in tbl if p>23),key=lambda p:len(allowed[p])/p)
    middle=[p for p in REST if 97<p<=157]
    last=[p for p in REST if p>157]
    require([p for p in REST if p<=23]==[11,17],'first stage')
    rows=n23=n97=n157=hits=0
    for r in representatives(allowed):
        rows+=1
        bits=init[r<=extra]&tbl[11][r%11]&tbl[17][r%17]
        n23+=bits.bit_count()
        for p in batch:
            bits &= tbl[p][r%p]
            if not bits:
                break
        n97+=bits.bit_count()
        while bits:
            j=bits.bit_length()-1
            bits^=1<<j
            h=r+j*P
            require(1<=h<=H,'endpoint')
            if all(h%p in allowed[p] for p in middle):
                n157+=1
                hits+=all(h%p in allowed[p] for p in last)
    require(rows==prod(len(allowed[p]) for p in BASE),'row count')
    require(n23>n97>n157>0 and hits==0,'scan result')
    return ','.join(map(str,(c,d,g,z,H,n23,n97,n157,hits)))


if __name__=='__main__':
    require(len(argv)<=2,'optional C++ output file')
    lines=[HEADER]
    print(HEADER,flush=True)
    for case in CASES:
        lines.append(scan(*case))
        print(lines[-1],flush=True)
    for file in [Path(__file__).with_suffix('.csv'),*map(Path,argv[1:])]:
        require(lines==file.read_text().splitlines(),file)
