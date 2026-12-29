"""The exceptional (2,5) balance at the tenth root of the 143 residual."""
from math import gcd, prod
from pathlib import Path
from sys import argv
from min14_sum143 import Y, iroot, require
from min14_trace143 import masks, PRIMES

G=iroot(Y,10)
A=G-10**14
B=G+10**14
HEADER='lower_exclusive,upper_inclusive,through71,through113,through163,through599'


def scan():
    require(A**10*10**10<Y*(10**10-51) and (10**10-51)*B**10>Y*10**10,'window')
    mods=[8]+PRIMES[1:]
    allowed={}
    for q in mods:
        require(gcd(q,Y)==1,q)
        allowed[q]={(Y*i*i-A)%q for i in range(1,q) if gcd(i,q)==1}
    reps=[1]
    t=1
    for q in mods:
        if q>23:
            break
        v=pow(t,-1,q)
        reps=[r+t*((s-r)*v%q) for r in reps for s in allowed[q]]
        t*=q
    require(t==892371480 and len(reps)==len(set(reps))==142560,'CRT')
    n,e=divmod(B-A,t)
    initial=[(1<<n)-1,(1<<(n+1))-1]
    tables={q:masks(q,allowed[q],t,n+1) for q in mods if 23<q<=113}
    first=[q for q in tables if q<=71]
    rest=[q for q in tables if q>71]
    mid=[q for q in mods if 113<q<=163]
    last=[q for q in mods if q>163]
    a=b=c=d=0
    for r in reps:
        require(1<=r<=t,'representative')
        bits=initial[r<=e]
        for q in first:
            bits&=tables[q][r%q]
        a+=bits.bit_count()
        for q in rest:
            bits&=tables[q][r%q]
            if not bits:
                break
        b+=bits.bit_count()
        while bits:
            j=bits.bit_length()-1
            bits^=1<<j
            h=r+j*t
            require(1<=h<=B-A,'bounds')
            if all(h%q in allowed[q] for q in mid):
                c+=1
                d+=all(h%q in allowed[q] for q in last)
    require(a>b>c>=d==0,'survivors')
    return ','.join(map(str,(A,B,a,b,c,d)))


if __name__=='__main__':
    require(len(argv)<=2,'optional C++ result')
    data=HEADER+'\n'+scan()+'\n'
    print(data,end='',flush=True)
    for p in [Path(__file__).with_suffix('.csv'),*map(Path,argv[1:])]:
        require(p.read_text()==data,p)
