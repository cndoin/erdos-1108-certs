"""Two cases for the odd-exponent support. See min14_split.md for prerequisites."""
from min14_abc import residuals, bound, check
from min14_abc_check import contradicts
from math import gcd


def max_count(r, shift):
    # R > 10^(18*k + shift), where k counts distinct primes.
    k = 0
    while 10**(18*(k+1)+shift) < r:
        k += 1
    return k


def patterns(r, threshold):
    """All exponent multisets surviving size, gcd and one-odd restrictions."""
    def walk(es, start, total):
        if len(es) >= 2 and gcd(*es)==1:
            odd = [e for e in es if e%2]
            if len(odd)>1 or (len(odd)==1 and
                    10**(9*total + (threshold-9)*odd[0]) < r):
                yield es
        e = start
        while 10**(9*(total+e)) < r:
            yield from walk(es+(e,),e,total+e)
            e += 1
    yield from walk((),2,0)


def row(d,r):
    result = []
    for y,shift in [(16,30),(18,18)]:
        k = max_count(r,shift)
        check(10**(18*k+shift) < r <= 10**(18*(k+1)+shift), d)
        _,w,left,right = bound(d,r,10**y,k)
        excluded = left > right
        if excluded:
            check(contradicts(r,d,k,y), ('independent check',d,y))
        result.extend([k,w,int(excluded)])
    return result


def main():
    eliminated = []
    print('d,k_one,w_one,Baker_excludes_one,k_many,w_many,Baker_excludes_many')
    for d,r in residuals().items():
        fields = row(d,r)
        print(d,*fields,sep=',')
        if fields[2] and fields[5]:
            eliminated.append(d)
        if d==149:
            check(fields==[11,48,1,12,49,1],fields)
            mult = {es for es in patterns(r,16) if len(es)==12}
            check(mult=={(2,)*10+(3,3),(2,)*9+(3,3,3)},mult)
    check(eliminated==[149,172,173,181,185,200,210,230,232,261,272],eliminated)


if __name__=='__main__':
    main()
