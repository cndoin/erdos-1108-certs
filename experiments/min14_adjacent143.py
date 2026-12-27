"""Characters at the two coprime pieces of R(142). Python standard library.

Let X = R(142) = P H, Y = R(143) = 143 X - 142 C, and b the product
of primes with odd exponent in Y. Parentheses (a/n) denote Jacobi symbols.

Both (b/P) and (b/H) are -1, since Y/b is a square coprime to X.
At P use Euler's criterion. At H use H = 1 mod 8 and reciprocity:
    (Y/H) = (-142 C/H) = (H/71) (H/283) (H/2283937).
H need not be prime. Multiplication would give (b/X) = +1, losing the
two individual negative signs. Since b and P are 3 mod 8, reciprocity
also gives (P/b) = +1 and (H/b) = -1.

Thus for one odd exponent its prime must have signs (-1,-1).
For two odd exponents their primes must have opposite signs in EACH
coordinate. The fifth-power character supplies a further restriction
if exactly one exponent is nonzero mod 5. No size assumption or abc
is used here. These conditions do not by themselves exclude a pattern.
"""
from math import factorial, gcd, isqrt, prod
from min14_d142 import P, require, verify

D = 959920164403200
C = 646354171


def residual(d):
    s = sum(factorial(i) for i in (14,17,24,d))
    require(s == D*C + factorial(d) and s%D == 0, 'prefix')
    return s//D


def certify():
    verify()
    x, y = residual(142), residual(143)
    h, rem = divmod(x,P)
    require(rem == 0 and gcd(h,P) == 1 and gcd(x,y) == 1, 'coprimality')
    require(y == 143*x - 142*C and y%8 == P%8 == 3 and h%8 == 1, 'identity')
    require(pow(y,(P-1)//2,P) == P-1, 'quadratic character at P')
    factors = (71,283,2283937)
    require(2*prod(factors) == 142*C, 'shift')
    for p, residue, sign in zip(factors,(5,98,1642883),(1,-1,1)):
        require(all(p%i for i in range(2,isqrt(p)+1)), ('prime',p))
        require(h%p == residue and pow(h,(p-1)//2,p) == sign%p, ('symbol',p))
    # For Y = z^e u^5 with e nonzero mod 5, chi(z) = chi(Y)^(1/e mod 5).
    require((P-1)%5 == 0, 'order')
    t = pow(y,(P-1)//5,P)
    require(t == 2811235370512158200839390 and pow(t,5,P) == 1, 'fifth character')
    targets = {e:pow(t,pow(e,-1,5),P) for e in range(1,5)}
    require(all(pow(v,e,P) == t for e,v in targets.items()), 'targets')
    return targets


if __name__ == '__main__':
    values = certify()
    print('Jacobi (b/P), (b/H) = -1, -1')
    print('For Y = z^e u^5, required z^((P-1)/5) modulo P by e mod 5')
    print(values)
