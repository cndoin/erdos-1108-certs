"""Reproduce and verify the list of exponent multisets passing size tests."""
from min14_pair import enumerate_patterns, lower_bound, factorial, D, C, require


def survivors(d):
    r = factorial(d)//D + C
    require(r < 10**233, d)
    return {es for es in enumerate_patterns(23) if lower_bound(es)<r}


def main():
    left,right = survivors(142),survivors(143)
    require(left<=right and len(left)==453, 'subset')
    require(right-left=={(3,4,6,6),(3,4,12),(7,10)}, 'difference')
    print('distinct_primes,sorted_exponents,passes_142,passes_143')
    for es in sorted(right,key=lambda x:(len(x),x)):
        print(len(es),' '.join(map(str,es)),int(es in left),1,sep=',')


if __name__=='__main__':
    main()
