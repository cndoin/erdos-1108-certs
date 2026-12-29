"""Standard-library check of published totals, examples and extremal offsets.
Does not replace complete replays. Run beside the text transcripts.
"""
from pathlib import Path
from math import isqrt,factorial
root=Path(__file__).resolve().parent
def check(b):
    if not b:raise ArithmeticError('check failed')

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def rows(stem):
    return (root/(stem+'.txt')).read_text(encoding='utf-8-sig').splitlines()
def verify_logs(stem,totals):
    data=rows(stem)
    check(data[-1].startswith('PASS'))
    columns=[0]*len(totals)
    for line in data:
        if not line.startswith('witness '):continue
        p,*counts=map(int,line.split()[1:])
        check(prime(p) and len(counts)==len(totals))
        columns=[x+y for x,y in zip(columns,counts)]
    check(columns==totals)
    print(stem,columns)
verify_logs('four_large',[3158583080])
verify_logs('more_shifts',[3258651806,3163159824,3158958098,3159518534])
verify_logs('one_million',[523644793])
verify_logs('four_square',[22525508])
check(rows('reverse')[-1]=='PASS reverse' and rows('replay')[-1]=='PASS all')

for A,c,offset in [(144,42225034,645),(1,92804092,645),(25,19648232,549),(121,85117193,608),(5041,70274457,604)]:
    for j in range(offset):
        p=c+j+1
        if prime(p):
            v=pow(factorial(j),-1,p)*(-1 if j%2==0 else 1)
            if pow(A+v,(p-1)//2,p)==p-1:break
    check(p==c+offset and prime(p) and pow(A+v,(p-1)//2,p)==p-1)
    print('offset witness',A,c,p)

sums=[(0,())]
for n in range(1,16):
    sums+=[(a+factorial(n),t+(n,)) for a,t in sums]
hits=[(t,isqrt(a)) for a,t in sums if t and isqrt(a)**2==a]
check(len(hits)==15)
check({(t,x) for t,x in hits if len(t) in (3,4)}=={
    ((1,2,3),3),((1,5,6),29),((4,5,7),72),((1,2,3,6),27),((1,4,8,9),635)})
print('PASS summary checks')
