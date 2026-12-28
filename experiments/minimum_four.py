"""Finite checks and rational constants for the four-term minimum theorem."""
from csv import reader
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import factorial, isqrt
from pathlib import Path
from sys import argv

from minimum_windows import close, require

ARCHIVE = Path(__file__).with_suffix('.csv')
HASH = 'ac2c1b0cf43125df046ac634de59b2c35a52a1c4469ccaaf42dc6207db7aa313'
WITNESS = {(6,9):101, (8,9,11,12):23, (10,12):19, (12,13,14,15):19,
           (12,13,14,18):43397, (14,17,24):283, (14,19,23,24):79,
           (15,16,21,22):17, (16,20,22):23, (17,19,20,24):42209}


def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))


def check_one(ns,p):
    x = sum(map(factorial,ns))
    require(prime(p) and x%p==0 and x%(p*p)!=0,('order one',ns,p))


def small():
    # Enumerate every subset before twice the largest prime <= m.
    keep = []
    for m in range(2,18):
        ps = [p for p in range(m//2+1,m+1) if prime(p)]
        for k in range(4):
            for suffix in combinations(range(m+1,2*ps[-1]),k):
                ns = (m,)+suffix
                if all(sum(map(factorial,ns))%(p*p)==0 for p in ps):
                    keep.append(ns)
        if m not in (2,4):
            require(close(m)<=6,('perfect power',m))
    require(keep==[(2,3),(4,5),*sorted(WITNESS)],'small enumeration')
    for ns,p in WITNESS.items():
        check_one(ns,p)
    for d in range(26,46):
        check_one((16,20,22,d),47 if d==28 else 23)
    return [ns for ns in keep if ns[0]>=11]


def constants():
    # Prove the few logarithmic inequalities using rational Taylor bounds.
    # After order n the term ratios are at most x/(n+1).
    def bounds(x,n=120):
        x = Q(x)
        partial = sum(x**k/factorial(k) for k in range(n+1))
        return partial,partial+x**n/factorial(n)*x/(n+1-x)
    require(bounds(22)[0]>2*10**9 and bounds(20)[1]<2*10**9,'20 < log(2e9) < 22')
    require(bounds(30)[1]<5*10**13 and bounds(1)[0]>2,'large threshold')
    require(bounds(Q(7,5))[0]>4,'log 4')
    require(3000*Q(45**3,10**9)+5*Q(45**2+45+1,31000)<Q(61,100),'middle')
    require(Q(1)+2*(30+Q(7,5)) < Q(213,100)*30,'A')
    require(Q(2*30**3,10**14)+4*Q(244,10000)<Q(1,10),'error')
    require(sum(Q(213,100)**j/30**(3-j) for j in range(4))/10==Q(265065229,270000000)<1,
            'large')
    require(4**5<=2048//2 and 4**7<=20000000//2,'block exponents')


def archive(paths,leaves):
    require(sha256(ARCHIVE.read_bytes()).hexdigest()==HASH,'band digest')
    with ARCHIVE.open() as f:
        rows = list(reader(f))
    require(rows[0]==['band','blocks','minima','direct','last_direct','pairs',
                      'triples','quads','passed'],'header')
    rows = [tuple(map(int,r)) for r in rows[1:]]
    require(len(rows)==10 and all(len(r)==9 and r[0]==i and r[2]>=r[3]>=r[-1]>=0
                                 for i,r in enumerate(rows)),'bands')
    require(list(map(sum,zip(*rows)))==[45,26355865,10**9-10,2014859,16842805,
                                        41527,4363,78600,len(leaves)],'totals')
    if paths:
        counts,left,second = map(Path,paths)
        require(counts.read_bytes()==ARCHIVE.read_bytes(),'first coverage')
        words = [tuple(map(int,r.split())) for r in left.read_text().splitlines()]
        require(words==leaves,'first leaves')
        require(second.read_text().splitlines()==['20000020,664877,6357,118186'],
                'second coverage')


if __name__=='__main__':
    require(len(argv) in (1,4),'optional counts, leaves and second run')
    constants()
    archive(argv[1:],small())
    print('Verified both outputs' if len(argv)==4 else 'Archive only. Run both C++ checks separately.')
    print('At most four terms, m>10 and powerful implies (14,17,24,d) with 26<=d<=565.')
    print('At most four terms and a perfect power implies m in {1,2,4}.')
