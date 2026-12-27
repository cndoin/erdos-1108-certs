"""Count necessary exponent multisets only. No abc assumption."""
from functools import cache
from math import gcd
from min14_split import patterns
from min14_abc import residuals,check


@cache
def counts(max_sum):
    # Unbounded knapsack over possible exponents. Keep the gcd and the
    # unique odd exponent (0 none, -1 more than one) in each state.
    states = [dict() for _ in range(max_sum+1)]
    states[0][(0,0)] = 1
    for e in range(2,max_sum+1):
        for weight in range(e,max_sum+1):
            for (g,o),n in states[weight-e].items():
                s = o if e%2==0 else (e if not o else -1)
                key = gcd(g,e),s
                states[weight][key] = states[weight].get(key,0)+n
    return states


def tally(r,threshold):
    return sum(n for w,group in enumerate(counts(58)) for (g,o),n in group.items()
               if g==1 and o!=0 and 10**(9*w+(threshold-9)*max(o,0))<r)


def main():
    print('d,patterns_at_1e13,patterns_at_1e16,removed')
    for d,r in residuals().items():
        check(r<10**(9*59),d)
        before,after = [tally(r,t) for t in [13,16]]
        if d==149:
            for t,n in [(13,before),(16,after)]:
                check(sum(1 for _ in patterns(r,t))==n,t)
            check((before,after)==(2138,1972),d)
        print(d,before,after,before-after,sep=',')


if __name__=='__main__':
    main()
