"""Finite identities for SIMPLE_PRIME_SIEVE.md, Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod

def check(ok, why):
    if not ok:
        raise ArithmeticError(why)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def residues(weights,m):
    a=[1]+[0]*(m-1)
    for w in weights:
        a=[x+a[(i-w)%m] for i,x in enumerate(a)]
    return a

def controls():
    triples=0
    for p in range(3,100,2):
        if not prime(p): continue
        terms=[factorial(i) for i in range(p)]
        window=[(-1)**(j+1)*pow(terms[j],-1,p)%p for j in range(p)]
        check(window==[x%p for x in reversed(terms)],'Wilson weights')
        check(all(factorial(p+j)//p%p==(-terms[j])%p for j in range(p)),'second layer')
        for a in range(1,p):
            xs=[(a*x+p//2)%p-p//2 for x in terms]
            for j,(x,y,z) in enumerate(zip(xs,xs[1:],xs[2:])):
                k,r=divmod(x*z-y*y-x*y,p)
                check(r==0 and y*y+k*p!=0 and (y*y+k*p)%x==0,'triple equation')
                check((y*pow(x,-1,p)-1)%p==j,'triple reconstruction')
                triples+=1
        for m in range(1,p):
            R=sum(v*v for v in Counter(window[:m]).values())
            hits=0
            for j in range(1,m):
                for i in range(j):
                    hits+=((terms[j]//terms[i]-(-1)**(j-i))%p==0)
            check(R==m+2*hits,'collision identity')
            for k in (1,isqrt(m),m):
                blocks=[window[i:min(i+k,m)] for i in range(0,m,k)]
                bound=len(blocks)*sum(v*v for b in blocks for v in Counter(b).values())
                check(R<=bound,'block comparison')
        if p<=31:
            low=residues(terms[1:],p*p)
            upper=residues([-v for v in terms],p)
            both=residues([factorial(j) for j in range(1,2*p)],p*p)
            for t in (0,1,7,144,-9):
                count=sum(low[(p*i-t)%(p*p)]*upper[-i%p] for i in range(p))
                check(count==both[-t%(p*p)],'conditional second layer')
    print('Centered triples, Wilson weights, collisions and double hits:',triples)

def selberg():
    # Truncated divisor support, not the full product.
    tested=0
    for gap in (1,2,6,10,15,42,70):
        ps=(3,5,7,11,13)
        family=sorted(prod(p**b for p,b in zip(ps,bits)) for bits in product([0,1],repeat=5))
        support=[d for d in family if d<=55]
        def mult(d,f):
            return prod(f(p) for p in ps if d%p==0)
        def mu(d):
            return mult(d,lambda p:-1)
        g={d:mult(d,lambda p:Q(1+(gap%p!=0),p)) for d in family}
        w={d:mult(d,lambda p:g[p]/(1-g[p])) for d in family}
        G=sum(w[d] for d in support)
        coeff={s:sum(mu(r//s)*mu(r)*w[r] for r in support if r%s==0)/(G*g[s]) for s in support}
        check(coeff[1]==1 and all(abs(v)<=d for d,v in coeff.items()),'weight bounds')
        form=sum(a*b*g[lcm(s,t)] for s,a in coeff.items() for t,b in coeff.items())
        check(form==1/G,'diagonalization')
        for n in range(37,500):
            value=sum(v for d,v in coeff.items() if n*(n+gap)%d==0)
            check(value**2>=int(gcd(n*(n+gap),prod(ps))==1),'majorant')
            tested+=1
    print('Selberg majorant instances:',tested)

def avoidance():
    # Compare direct finite enumeration with the event decompositions.
    primes=(3,5,7)
    shifts=(0,1)
    n=14
    words=[0]
    for i in range(1,n+1):
        words+=[x+factorial(i) for x in words]
    no_hits=no_simple=exception=0
    for x in words:
        hits=[p for p in primes if any((x+t)%p==0 for t in shifts)]
        simple=[p for p in hits if any((x+t)%p==0 and (x+t)%(p*p) for t in shifts)]
        no_hits+=not hits
        no_simple+=not simple
        if hits and not simple:
            p=max(hits)
            check(any((x+t)%(p*p)==0 for t in shifts),'largest hit')
            exception+=1
        check(len(hits)-len(hits)*(len(hits)-1)//2<=int(bool(hits))<=len(hits),'Bonferroni')
    check(no_simple==no_hits+exception and exception>0 and no_hits>0,'decomposition')
    print('Avoidance words, ordinary, simple, difference:',len(words),no_hits,no_simple,exception)

if __name__=='__main__':
    controls()
    selberg()
    avoidance()
