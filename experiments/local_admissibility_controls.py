"""Exact finite controls for LOCAL_ADMISSIBILITY.md. No asymptotic estimates."""
from math import factorial, gcd, isqrt

def check(ok,msg):
    if not ok:raise ArithmeticError(msg)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def repeated(x,p):
    return x%(p*p)==0

def controls():
    words=[0]
    examples=0
    for n in range(1,17):
        words += [x+factorial(n) for x in words]
        ps=[p for p in range(2,n+2) if prime(p)]
        rough=sufficient=necessary=0
        for x in words:
            if any(x%p==0 and not repeated(x,p) for p in ps if 2*p<=n+1):
                continue
            necessary+=1
            if any(x%p==0 for p in ps if 2*p>n+1):continue
            sufficient+=1
            unit=gcd(x,factorial(n+1))==1
            rough+=unit
            # One simultaneous extension serving several mixed prime powers.
            if n>11:continue
            y=x
            for j in range(n+1,32):
                if prime(j+1) and y%(j+1)==0:y+=factorial(j)
            if not y:y+=factorial(100)
            for m in (1,8,9,121,2**4*3**2*13*29,5*7**2*31):
                a=1
                b=y
                phi=m
                for p in range(2,32):
                    if not prime(p) or m%p:continue
                    phi=phi//p*(p-1)
                    check(b%p!=0 or repeated(b,p),'simple factor in support')
                    while b%p==0:
                        a*=p
                        b//=p
                check(a*b==y and gcd(b,m)==1,'unit part')
                check(not unit or a==1,'power construction')
                check((a*pow(b,1+phi,m)-y)%m==0,'lift')
                examples+=1
        check(0<rough<=sufficient<=necessary,'sandwich')
        if n in (4,8,12,16):
            print('length, coprime, sufficient, necessary:',n,rough,sufficient,necessary)
    print('PASS, lifts:',examples)

if __name__=='__main__':controls()
