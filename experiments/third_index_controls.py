"""Exact interpolation checks for docs/THIRD_INDEX.md."""
from fractions import Fraction as Q
from math import comb, factorial, prod


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def forms(q,l):
    nodes = [Q(i) + a for a in (Q(0),Q(1,q)) for i in range(l+1)]
    scale = factorial(l)*prod(q*h+1 for h in range(-l,l+1))
    ab = [[0]*(l+1) for _ in range(2)]
    for x in nodes:
        weight = scale/prod(x-y for y in nodes if x != y)
        check(weight.denominator == 1,'integral weight')
        for i in range(int(x)+1):
            ab[int(x.denominator > 1)][i] += int(weight)*comb(int(x),i)
    a,b = ab
    check(b[0], 'constant term')
    c = [Q(1)]
    for i in range(1,2*l+2):
        c.append(c[-1]*(Q(1,q)+1-i)/i)
    for i in range(2*l+2):
        s = (a[i] if i <= l else 0) + sum(b[j]*c[i-j] for j in range(min(i,l)+1))
        check(s == (0 if i <= 2*l else Q(scale,factorial(2*l+1))), 'order of contact')
    return a,b,c


def evaluate(coefs,z):
    return sum(v*z**i for i,v in enumerate(coefs))


def test():
    determinants = local = 0
    for q in (3,5,7,13,101):
        for l in range(10):
            a,b,ser = forms(q,l)
            if l:
                det = [0]*(2*l)
                for i in range(l+1):
                    for j in range(l):
                        det[i+j] += a[i]*prev_b[j]-b[i]*prev_a[j]
                check(not any(det[:-1]) and det[-1] != 0,'consecutive forms')
                determinants += 1
            prev_a, prev_b = a,b
            for m in (3,7,12,21):
                z = factorial(m)
                for p in (2,3,5,7,11,13,17,19):
                    if p > m or p == q or (p-1)%q == 0:
                        continue
                    v = 0
                    u = z
                    while u%p == 0:
                        v += 1
                        u //= p
                    modulus = p**((2*l+1)*v)
                    root = evaluate(ser[:-1],z)
                    check(root.denominator%p != 0, 'integral binomial series')
                    y = root.numerator*pow(root.denominator,-1,modulus)%modulus
                    check(pow(y,q,modulus) == (1+z)%modulus,'truncated root')
                    check((evaluate(a,z)+y*evaluate(b,z))%modulus == 0, 'linear form')
                    local += 1
    print('PASS adjacent determinants and local forms:',determinants,local)


if __name__ == '__main__':
    test()
