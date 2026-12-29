"""Independent extremal check by vertices, plus trace and endpoint controls."""
from csv import DictReader
from hashlib import sha256
from math import factorial, gcd, prod
from pathlib import Path

from min14_trace143_orders import CASES, K, OUTPUT, RULES, RUNS, Y, m, require
from min14_trace143 import masks, parameters


def vertices(w):
    # Close the strict inequalities in log coordinates. A vertex has
    # one free block of equal entries, all other blocks at their floors.
    floors=[]
    for j,e in enumerate(w):
        other=gcd(*(w[:j]+w[j+1:]))
        floors.append(max([K]+[v for (d,r),v in RULES.items() if other%d==0 and e%d==r]))
    n=len(w)
    for mask in range(1<<(n-1)):
        cuts=[0]+[j for j in range(1,n) if mask>>(j-1)&1]+[n]
        blocks=list(zip(cuts,cuts[1:]))
        fixed=[max(floors[:b]) for a,b in blocks for _ in range(a,b)]
        for a,b in blocks:
            power=sum(w[a:b])
            den=prod(v**e for i,(v,e) in enumerate(zip(fixed,w)) if i<a or i>=b)
            if fixed[a]**power*den>Y or (b<n and fixed[b]**power*den<Y):
                continue
            # rho^power = A/B
            yield prod(fixed[:a]+fixed[b:])**power*Y**(b-a),den**(b-a),power


def orders():
    data=list(DictReader(OUTPUT.read_text().splitlines()))
    source=list(DictReader(m.ORDERS.read_text().splitlines()))
    require(len(data)==len(source)==81,'table length')
    for old,row in zip(source,data):
        require(tuple(row.values())[:3]==tuple(old.values())[:3],'row labels')
        words=old['remaining_orders'].split()
        values={s:list(vertices(tuple(map(int,s)))) for s in words}
        for label,(c,d,_) in zip('YFS',CASES):
            hits=[]
            for s,v in values.items():
                require(v,s)
                pairs=[((1000*c**4)**n*A**4,(d*Y)**n*B**4,n) for A,B,n in v]
                if any(x>=182**n*y for x,y,n in pairs) and any(x<=1004**n*y for x,y,n in pairs):
                    hits.append(s)
            require(hits==row[label+'_band'].split(),(label,words,hits))


def trace():
    path=Path(__file__).with_name('min14_trace143.csv')
    require(sha256(path.read_bytes()).hexdigest()=='1b183aafcbfda5758b990ac4e3e544cb7813738fdd6ad3304d2430916aa8d125','archive')
    rows=list(DictReader(path.read_text().splitlines()))
    require(len(rows)==3 and Y*959920164403200==sum(map(factorial,[14,17,24,143])),'inputs')
    for row,(c,d,_),(H,G,base) in zip(rows,CASES,RUNS):
        a,b,g,z=parameters(c,d,H,G)
        require((c,d,g,z,H)==tuple(map(int,list(row.values())[:5])),'constants')
        require(((z+H+1)**2*g*g-4*d*Y)*(d*Y-G)>G**2,'first omitted trace')
        P=prod(base)
        for q in (11,13,17,41,43,47,53,103):
            if P%q==0:
                continue
            allowed={(a*i*i+b*u-z)%q for i in range(q) for u in range(q) if (i*i*u-Y)%q==0}
            for length in (63,64,65,129):
                mask=masks(q,allowed,P,length)
                for r,x in enumerate(mask):
                    direct=sum(1<<j for j in range(length) if (r+j*P)%q in allowed)
                    require(x&((1<<length)-1)==direct,(r,q,length))
        for h in (1,P-1,P,P+1,H-1,H,H+1):
            r=(h-1)%P+1
            require(((h-r)//P<H//P+(r<=H%P))==(h<=H),'endpoint')


if __name__=='__main__':
    trace()
    orders()
    print('All 422 vertex comparisons at three scales, trace masks and endpoints passed.')
