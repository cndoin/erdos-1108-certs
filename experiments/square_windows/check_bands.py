"""Check the band ledger; this is not a substitute for replaying the sieve."""
from csv import reader
from math import isqrt
from pathlib import Path
import argparse

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def check(path, bands=400, reverse=False):
    require(4 <= bands <= 400, 'expected 4..400 complete bands')
    with path.open(encoding='utf-8-sig',newline='') as f:
        head, *rows = reader(f)
    require(head[:7] == ['lo','hi','a','b','c','max_p_a','max_q_b'], 'header')
    lower = 100005001 if reverse else 100002049
    ps = [n for n in range(lower,lower+4000)
          if all(n % d for d in range(2,isqrt(n)+1))][:48]
    require(list(map(int,head[7:])) == ps, 'prime list')
    require(len(rows) == bands, 'incomplete ledger')
    totals = [0,0,0]
    maxima = [0,0]
    for i,row in enumerate(rows):
        lo,hi,a,b,c,h,k,*hist = map(int,row)
        require((lo,hi)==(250000*i+1,250000*(i+1)), 'band endpoints')
        require(a == 250000-4*(i==0), 'eligible a count')
        require(1<=h<=1024 and 1<=k<=1024, 'offsets')
        require(0<b<=a*(h-1) and 0<c<=(b-(i==0))*(k-1), 'branch counts')
        require(len(hist)==48 and min(hist)>=0 and sum(hist)==c, 'leaf accounting')
        totals = [s+t for s,t in zip(totals,(a,b,c))]
        maxima = [max(maxima[0],h),max(maxima[1],k)]
        if i==3:
            require(totals==[999996,23539517,523644793] and maxima==[308,408],
                    'cross-check with one_million.py')
    return totals,maxima

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path',type=Path,nargs='?',default=Path(__file__).with_name('one_large.csv'))
    parser.add_argument('--bands',type=int,default=400)
    args=parser.parse_args()
    totals,maximum=check(args.path,args.bands)
    print('FULL' if args.bands==400 else 'PARTIAL', 'bands',args.bands,
          'a,b,c',*totals,'maxima',*maximum)
