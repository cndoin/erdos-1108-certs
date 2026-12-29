"""Check integer consequences at d=143. Replay the shifted scan separately."""
from collections import Counter
from csv import DictReader, reader
from fractions import Fraction
from itertools import accumulate
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

from min14_order143 import K, NEW, Y, allocations, audit, require

ROOT = Path(__file__).resolve().parent
UNIT = 10**18
G = 585175850142102398066164753880950505982
A = G-UNIT//2
B = G+UNIT//2
UP = Fraction(K**16,Y)
DOWN7 = Fraction(Y,K**24)
SCAN = ROOT/'min14_balance143.csv'
CONTROL = ROOT/'min14_balance143_check.csv'
THROUGH89,THROUGH139 = 3623133488,3242354
ORDERS = ROOT/'min14_order143.csv'
TABLE = ROOT/'min14_balance143_orders.csv'


def arithmetic():
    require(Y*959920164403200==sum(map(factorial,[14,17,24,143])),'sum')
    require(G**6<Y<(G+1)**6 and Y%8==3,'root')
    require(Y-A**6>10**96*A**3 and B**6-Y>10**96*B**3,'endpoints')
    require(K==27*2**44 and 167<UP<168 and 10**119*DOWN7<1,'band')
    require(Fraction(Y,K**18)**7<DOWN7 and K**18>10**31*Y,'three factors')
    require(K**6*Y**2>10**(53*6)*K**16 and Y**8>10**(67*24)*K**16,'radical')
    require(NEW[7,5]**5 * NEW[5,2]**7 > Y,'57')
    # Independent nonpower checks for gcd 2,3,5,7 in the small enumeration.
    for e,p in [(2,13),(3,31),(5,31),(7,29)]:
        require(Y%p not in {pow(i,e,p) for i in range(p)},('power',e))


def check_scan(path,control):
    with path.open() as f:
        header,row = reader(f)
    require(header=='lower_exclusive upper_inclusive classes period through89 through139 through599'.split(),'header')
    ps=[p for p in range(3,38) if all(p%i for i in range(2,p))]
    count=prod((p-1)//2 for p in ps)
    t=8*prod(ps)
    require((count,t)==(538876800,29682952539240),'period')
    counts=(THROUGH89,THROUGH139,0)
    require(tuple(map(int,row))==(A,B,count,t,*counts),'shifted scan')
    with control.open() as f:
        header,row=reader(f)
    require(header=='rows through89 through139 through599'.split(),'control header')
    require(tuple(map(int,row))==(145672800,*counts),'independent scan')
    left=[3,5,7,11,29,41,47,53,59]
    right=[13,17,19,23,31,37,43]
    require(set(left+right)=={p for p in range(3,60) if all(p%i for i in range(2,p))},'CRT primes')
    require(8*prod(left)==1614654342840 and prod(right)==4763274217,'CRT coefficients')
    require(prod((p-1)//2 for p in left)==145672800 and
            prod((p-1)//2 for p in right)==26943840,'independent class counts')


def classify(w,b):
    # Compare R = x^2/y^3 using all consecutive ratios of increasing primes.
    c=tuple(e-6*j for e,j in zip(w,b))
    slopes=[Fraction(s,t) for s,t in zip(accumulate(c[::-1]),accumulate(w[::-1]))]
    require(min(slopes)<max(slopes),w)
    def bound(v):
        m,n=v.numerator,v.denominator
        return Fraction(Y)**m * Fraction(K)**(n*sum(c)-m*sum(w)),n
    lo,n=bound(min(slopes))
    hi,k=bound(max(slopes))
    if lo>=UP**n:
        return 'large_x'
    if hi**7<=DOWN7**k:
        return 'large_y'
    return 'middle'


def direct(i,j,word=()):
    if not i and not j:
        if gcd(*word)==1 and sorted(word)!=[5,7]:
            yield word
        return
    for u in range(min(i,2)+1):
        for v in range(min(j,1)+1):
            if u+v:
                yield from direct(i-u,j-v,word+(2*u+3*v,))


def middle_by_products():
    # Independent derivation. Enumerate the small multiplicity budgets only.
    # Take every suffix in turn and check whole-product monotonicity by hand
    # with integer exponents, without computing any slopes.
    words=set()
    domain=set()
    for i in range(1,4):
        for j in range(1,3):
            for w in direct(i,j):
                require(w not in domain,'duplicate')
                domain.add(w)
                c=[e-6*(e%2) for e in w]
                for k in range(len(w)):
                    m,n=sum(c[k:]),sum(w[k:])
                    d=[n*t-m*e for t,e in zip(c,w)]
                    # Y^m K^sum(d) is an extremal value of R^n if all
                    # partial products have the same direction.
                    s=[sum(d[r:]) for r in range(len(d))]
                    if min(s)>=0 and Y**max(0,m+n)*K**sum(d)>=K**(16*n)*Y**max(0,-m-n):
                        break
                    if max(s)<=0 and Y**max(0,7*m-n)*K**max(0,24*n+7*sum(d))<=(
                            Y**max(0,n-7*m)*K**max(0,-24*n-7*sum(d))):
                        break
                else:
                    words.add(w)
    require(len(domain)==97,'direct domain')
    return words


def canonical_cube(w):
    # All even exponents go to the square. An odd exponent 9 contributes
    # three copies to the cube base, not just its squarefree part.
    require(all(e%2==0 or e%3==0 for e in w),w)
    return tuple(e//3 if e%2 else 0 for e in w)


def report():
    require(ORDERS.read_text().splitlines()==audit(),'input orders')
    bins=Counter()
    canonical=Counter()
    middle=set()
    rows=['list,increasing_order,y_exponents,canonical_23,comparison']
    for r in DictReader(ORDERS.read_text().splitlines()):
        for code in r['remaining_orders'].split():
            w=tuple(map(int,code))
            for b in allocations(w):
                a=tuple((e-3*j)//2 for e,j in zip(w,b))
                status=classify(w,b)
                yes=r['canonical_23']=='1' and b==canonical_cube(w)
                bins[status]+=1
                if yes:
                    canonical[status]+=1
                if status=='middle':
                    require(sum(a)<=3 and sum(b)<=2 and max(a)<=2 and max(b)<=1,w)
                    require(r['square_cube_assignments']=='1' and w not in middle,w)
                    require(any(i and not j for i,j in zip(a,b)),('outside y',w))
                    middle.add(w)
                rows.append(','.join([r['exponents'],code,''.join(map(str,b)),str(int(yes)),status]))
    require(bins=={'large_x':209,'large_y':177,'middle':64},bins)
    require(canonical=={'large_x':106,'large_y':65,'middle':34},canonical)
    require(middle==middle_by_products(),'independent enumeration')
    codes={''.join(map(str,sorted(w))) for w in middle}
    require(codes==set('23 34 223 233 234 334 2223 2233 2334 22233 25 235 237 255 345 2235'.split()),codes)
    return rows


if __name__=='__main__':
    require(len(argv) in (1,3),'supply both replays or neither')
    arithmetic()
    check_scan(SCAN,CONTROL)
    if len(argv)==3:
        for path,raw in zip((SCAN,CONTROL),argv[1:]):
            require(path.read_bytes()==Path(raw).read_bytes(),('replay mismatch',raw))
    require(TABLE.read_text().splitlines()==report(),'comparison table')
    print('Both replays matched' if len(argv)==3 else 'Archives only, replay both scans separately')
    print('All assignments by order 209 / 177 / 64, canonical 106 / 65 / 34.')
    print('The middle range permits 16 lists, 10 canonical. No global deletion.')
