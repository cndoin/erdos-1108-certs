"""Finite check of the unit-congruence lemma. No size restrictions here."""
from math import gcd, prod
from min14_joint import audit, C, residual, require


def bezout(es):
    # Inductively express the gcd as a signed sum.
    g = es[0]
    coeff = [1]
    for e in es[1:]:
        h = gcd(g,e)
        a = next(i for i in range(e+1) if (h-g*i)%e==0)
        coeff = [a*u for u in coeff] + [(h-a*g)//e]
        g = h
    require(sum(u*v for u,v in zip(coeff,es))==1,es)
    return coeff


def main():
    ps = [n for n in range(2,1201) if all(n%k for k in range(2,n))]
    # Includes all powers of small primes used in the modular rules.
    m = prod(p**4 for p in ps)
    x,y = residual(142),residual(143)
    require(gcd(x*y,m)==1 and y==143*x-142*C, 'identity')
    counts = {142:0,143:0}
    for d,es,_,ok in audit():
        if not ok:
            continue
        r = residual(d)
        base = [pow(r,c,m) for c in bezout(es)]
        require(prod(pow(z,e,m) for z,e in zip(base,es))%m==r%m, (d,es))
        counts[d] += 1
    print(counts, 'compatible unit-residue pairs',prod(counts.values()))


if __name__=='__main__':
    main()
