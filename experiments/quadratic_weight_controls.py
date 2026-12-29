"""Rational controls for docs/QUADRATIC_WEIGHT.md."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def constants():
    # Compare logs by positive exponential series or a lower series for atanh.
    def exp_lower(x):
        return sum(x**j/factorial(j) for j in range(18))
    check(exp_lower(Q(52,10)) > 179, 'log(179e)<6.2')
    check(exp_lower(Q(7,10)) > 2 and exp_lower(Q(11,10)) > 3, 'logs 2 and 3')
    t = Q(29,59)
    log_ratio_lower = 2*sum(t**j/j for j in range(1,16,2))
    check(15*(1+log_ratio_lower) > 31, 'main term')
    # Exponents in thousandths
    cost = 30*(Q(62,10)+Q(7,10))+44
    saving = 500-50-44-(44+30)//2
    check(cost == 251 and saving == 369, 'collision and amplification')
    check(cost-saving+44 == -74 and -74+30*Q(11,10) == -41, 'errors')


def subsets(s, k):
    for j in range(min(k,len(s))+1):
        for a in combinations(sorted(s),j):
            yield frozenset(a)


def check_family(primes, k):
    n = min(primes)-1
    all_sets = list(subsets(primes,len(primes)))
    family = list(subsets(primes,k))

    def U(hits):
        return sum(prod(Q(1-p*int(p in hits),p-1) for p in a) for a in family)

    G = Q(U(frozenset()))
    coeffs = defaultdict(Q)
    for a in family:
        for s in subsets(a,k):
            coeffs[s] += prod(Q(-p if p in s else 1,p-1) for p in a)/G
    squared = defaultdict(Q)
    for s,u in coeffs.items():
        check(abs(u) <= (1+Q(1,n))**k,'linear coefficient')
        for t,v in coeffs.items():
            squared[s|t] += u*v
    for s,u in squared.items():
        check(len(s) <= 2*k, 'degree')
        check(abs(u) <= 3**len(s)*(1+Q(1,n))**(2*k), 'quadratic coefficient')
    independent = Q(0)
    for hits in all_sets:
        w = (U(hits)/G)**2
        check(w >= int(not hits), 'pointwise majorant')
        check(w == sum(c for s,c in squared.items() if s <= hits), 'expansion')
        independent += w*prod(Q(1 if p in hits else p-1,p) for p in primes)
    check(independent == 1/G, 'orthogonality')
    # A deliberately dependent law, with one atom for each shifted sum.
    for b in (-9,0,12):
        vals = [b+sum(factorial(i) for i in S) for S in combinations(range(1,8),3)]
        hits = [frozenset(p for p in primes if x%p == 0) for x in vals]
        actual = sum((U(h)/G)**2 for h in hits)/len(hits)
        error = Q(0)
        for s in squared:
            m = prod(s)
            diff = Q(sum(x%m == 0 for x in vals),len(vals))-Q(1,m)
            error += abs(diff)
        check(abs(actual-independent) <= error*3**(2*k)*(1+Q(1,n))**(2*k),
              'dependent comparison')
    return len(all_sets)


if __name__ == '__main__':
    constants()
    primes = [11,13,17,19,23,29,31]
    total = sum(check_family(primes[:j],k) for j in range(2,8)
                for k in range(min(4,j)+1))
    print('PASS quadratic weight atoms, independent and dependent checks:',total)
