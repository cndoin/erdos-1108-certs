"""Size and parity restrictions for d=143. See min14_cap143.md for inputs."""
from csv import DictReader
from math import prod
from min14_live143 import (ROOT, R, PI, RULES, EXTRA, HIGH, OLD, arithmetic, audit,
                           coverage, power_rows, require)

B = 8_400_000_000_000
SQUARE = 3*10**18
SEVENTH = 2*10**17
POINTS = (PI[-1], (3000,108340298703), (4500,160161747327),
          (5750,202878502933), (7000,245277688804), (8400,292462199848))
TESTS = {**RULES, (2,1):SQUARE, (7,3):SEVENTH}


def check_ranges(primes, squares, seventh):
    with primes.open() as f:
        rows = [(int(r['lower_exclusive']),int(r['upper_inclusive']),
                 int(r['primes']),int(r['divisors'])) for r in DictReader(f)]
    expected = [(x*10**9,y*10**9,b-a,0)
                for (x,a),(y,b) in zip(POINTS,POINTS[1:])]
    require(rows == expected and rows[-1][1] == B, 'prime coverage')
    with squares.open() as f:
        data = list(DictReader(f))
    require(len(data)==2, 'two square blocks')
    for i,row in enumerate(data,1):
        lo,hi = int(row['lower_exclusive']),int(row['upper_inclusive'])
        require((lo,hi) == (i*10**18,(i+1)*10**18) and hi <= SQUARE, row)
        require(int(row['classes'])==538876800 and int(row['period'])==29682952539240, row)
        require(int(row['through89']) > int(row['through139']) > 0 and int(row['pair_hits']) == 0, row)
    require(hi == SQUARE, 'square endpoint')
    power_rows(seventh, {(7,3):SEVENTH})


def floors(es, bound=B, tests=TESTS):
    bounds = [bound]*len(es)
    for (q,e),h in tests.items():
        outside = [i for i,k in enumerate(es) if k%q]
        if len(outside)==1 and es[outside[0]]%q == e:
            j = outside[0]
            bounds[j] = max(bounds[j],h)
    return tuple(bounds)


def minimum(es, bound=B, tests=TESTS):
    return prod(x**e for x,e in zip(floors(es,bound,tests),es))


def classify():
    arithmetic()
    require(B**17 < R < B**18, 'exponent budget')
    require(B**14 * SQUARE**3 > R and B**12 * SQUARE**5 > R, 'cap')
    for es,x in audit():
        if x>=R:
            continue
        base = minimum(es,B,RULES)
        value = minimum(es)
        require(x<=base<=value,es)
        if base>=R:
            reason = 'prime_bound'
        elif value<R:
            reason = 'open'
        elif minimum(es,B,{**RULES,(2,1):SQUARE})>=R:
            reason = 'square'
        else:
            require(minimum(es,B,{**RULES,(7,3):SEVENTH})>=R,es)
            reason = 'seventh'
        yield es,value,reason


def cube_intervals():
    # Exactly k distinct cubes and 7-k squares. Here b is the product of
    # the cubed primes. Invert the strict inequality b^3 B^(14-2k) < R.
    for k in (1,2,3):
        low = max(SQUARE,B**k)
        n = (R-1)//B**(14-2*k)
        left,right = 0,1 << ((n.bit_length()+2)//3)
        while right-left>1:
            mid = (right+left)//2
            if mid**3 <= n:
                left = mid
            else:
                right = mid
        require(left**3<=n<(left+1)**3 and low<left,k)
        yield k,low,left


def main():
    coverage(ROOT/'min14_rough143.csv')
    power_rows(ROOT/'min14_extra143.csv', EXTRA)
    power_rows(ROOT/'min14_high143.csv', HIGH)
    power_rows(ROOT/'min14_joint.csv', OLD, historical=True)
    check_ranges(ROOT/'min14_extend143.csv',ROOT/'min14_square143.csv',
                 ROOT/'min14_seventh143.csv')
    print('exponents,coefficient,power_of_ten,first_decisive_test')
    for es,x,reason in classify():
        n = 0
        while x%10 == 0:
            x //= 10
            n += 1
        print(' '.join(map(str,es)),x,n,reason,sep=',')


if __name__=='__main__':
    main()
