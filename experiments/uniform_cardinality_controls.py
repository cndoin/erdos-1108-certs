"""Exact checks accompanying UNIFORM_CARDINALITY.md. No asymptotic claim."""
from fractions import Fraction
from math import comb, factorial

def check(ok,context):
    if not ok:raise ArithmeticError(context)

def main():
    s=sum(factorial(j) for j in range(1,22))
    check(s%121==11 and factorial(22)%121==0,'dense endpoint')
    cases=0
    for n in range(6,45):
        k=n//2
        for r in range(1,n):
            # Conditional size of a cylinder with j initial ones in fixed positions.
            peak=max(comb(n-k,i)*r**i*(n-r)**(n-k-i) for i in range(n-k+1))
            normal=comb(n,r)*r**r*(n-r)**(n-r)
            for j in range(k+1):
                if not 0<=r-j<=n-k:continue
                actual=Fraction(comb(n-k,r-j),comb(n,r))
                biased=Fraction(r**j*(n-r)**(k-j),n**k)
                check(actual<=biased*Fraction(n**k*peak,normal),'conditioning')
                cases+=1
            if r>=5:
                for m in range(1,n-3):
                    # Event includes fixed five positions starting at m, none below.
                    count=comb(n-m-4,r-5)
                    joint=Fraction(count,comb(n,r))
                    upper=Fraction(r,n)**5*Fraction(n-m-4,n-5)**(r-5)
                    check(joint<=upper,'sampling without replacement')
    # All sparse windows and all sufficiently large margins in the proof
    # use strict rational exponent inequalities, independent of rounding.
    betas=[Fraction(3,5)+j*Fraction(3,100) for j in range(4)]
    check(Fraction(17,30)+Fraction(1,100)<min(betas) and
          all(u<v for u,v in zip(betas,betas[1:])) and
          max(betas)<Fraction(3,4),'short intervals')
    print('PASS: dense residue, sparse sampling, rational exponents,',cases,'cylinders')

if __name__=='__main__':main()
