"""Exact controls for the composite-exponent and variable-degree argument."""
from math import factorial, prod, gcd, comb
from third_index_controls import forms, check


def strip(m, q):
    # Largest divisor of m supported on primes dividing q.
    co = m
    while (g := gcd(co, q)) > 1:
        co //= g
    return m//co


def compact(q, l):
    z = factorial(l)
    scale = strip(z, q)
    src, dst, _ = forms(q, l)
    out = [[0]*(l+1) for _ in range(2)]
    for side in range(2):
        for i in range(l+1):
            lo, hi = (i-l, i) if side else (-i, l-i)
            numerator = prod(q*h+1 for h in range(-l,l+1) if h < lo or h > hi)
            sign = (-1)**(l-i+(1-side)*(l+1))
            num = sign*numerator*scale*q**(l+1)
            den = factorial(i)*factorial(l-i)
            check(num % den == 0, "integrality")
            for j in range(i+1):
                out[side][j] += (num//den)*comb(i,j)
    for a,b in zip(out, (src,dst)):
        check(all(w*z == v*scale for w,v in zip(a,b)), "scaled weights")
        check(sum(map(abs,a)) <= (64*q**3)**(l+1), "height")
        check(a[-1] != 0, "leading term")
    return out


def cutoff(k, x):
    d = 1
    missing = []
    m = k
    for p in range(2, k+1):
        if m == 1:
            break
        if m % p:
            continue
        t = 1
        while m % p == 0 and t*p <= x:
            m //= p
            t *= p
            d *= p
        if m % p == 0:
            missing.append(t*p)
            while m % p == 0:
                m //= p
    return d, missing


def main():
    contacts = residues = 0
    for q in (2,3,4,5,6,7,9,12,15,16,24,60,97):
        for l in list(range(13))+[17,25]:
            A,B = compact(q,l)
            if l in range(1,13):
                det = [0]*(2*l)
                for i in range(l+1):
                    for j in range(l):
                        det[i+j] += A[i]*b[j]-B[i]*a[j]
                check(det[-1] and not any(det[:-1]), "determinant")
            a,b = A,B
            contacts += 1
    for k in range(2,601):
        for x in (1, 2, 3, 5, 8, 17, 35):
            d, bad = cutoff(k,x)
            check(k % d == 0 and all(t > x and k % t == 0 for t in bad), "divisor")
            for r in range(k):
                if gcd(r,k) != 1:
                    continue
                check((d % gcd(k,r-1) == 0) == all((r-1)%t for t in bad),
                      "allowed class")
                residues += 1
    print("PASS normalized interpolation pairs and residue classes", contacts, residues)


if __name__ == "__main__":
    main()
