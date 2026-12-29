"""Independent factorial reconstruction and checks of the consequences at 143."""
from csv import DictReader
from hashlib import sha256
from itertools import accumulate
from math import gcd, prod

import min14_six143 as a
import min14_six143_orders as orders
from min14_order1400 import ORDERS, RULES, Y, prior, require
from min14_order1400_tests import words
from min14_trace143_orders import OUTPUT, CASES
from min14_radical143 import check_archives, check_radicals
from min14_six143 import H, W

OLD=['b590f30e95d0c2b4a2146ef323385a822461b892afe7aa9c0cfe3aaae853af3d',
     '0ca4e9658a6aae158de33b788ec6cf3d6cfd9fed8dd7fbd806eeeba48c2fe710']


def recovered(records):
    for s,digest in zip((1,5),OLD):
        data=[(4,r,n,x,y) for t,r,n,x,y in records if (t,r)==(64,s)]
        raw=a.HEADER+'\n'+''.join(','.join(map(str,row))+'\n' for row in data)
        require(sha256(raw.encode()).hexdigest()==digest,('recovered prefix',s))


def arithmetic():
    intervals=a.records(a.PROGRESS)
    recovered(intervals)
    # Pick one value per tile from the cumulative outputs by differencing
    # consecutive products. Verify that all 32 tiles occur exactly once.
    pieces={}
    previous={}
    for start,s,n,v,u in intervals:
        key=(start,s)
        if n<W:
            continue
        require(n%W==0 and v*u%Y==1,'tile length or inverse')
        i=start+n//W-1
        require((i,s) not in pieces,'duplicate')
        pieces[i,s]=v*previous.get(key,1)%Y
        previous[key]=u
    require(set(pieces)=={(i,s) for i in range(64,80) for s in (1,5)},'coverage')
    factorial={n:(r,u) for n,r,u in a.numbers(a.FACTS.read_bytes(),a.FHEAD)}
    frontier=a.numbers(a.UNITS.read_bytes(),a.UHEAD)
    require(len(frontier)==8,'eight frontiers')
    z=factorial[27*H][0]
    for i,(end,r,u) in enumerate(frontier,72):
        z=z*pieces[i,1]*pieces[i,5]%Y
        require(end==(i+1)*6*W and z==r and pow(z,-1,Y)==u,'frontier replay')
    # Check an identity with the common multiples on the left.
    def multiples(step):
        b=30*H//step
        c=24*H//step
        return pow(step,b-c,Y)*factorial[b][0]*factorial[c][1]%Y
    require(multiples(1)*multiples(6)%Y==
            prod(pieces.values())*multiples(2)*multiples(3)%Y,'inclusion-exclusion')
    for scale in (1,2,4,16,256):
        groups=[prod(range(i,30*scale+1,6)) for i in (24*scale+1,24*scale+5)]
        require(prod(range(24*scale+1,30*scale+1))*prod(range(24*scale+6,30*scale+1,6))==
                prod(groups)*prod(range(24*scale+2,30*scale+1,2))*
                prod(range(24*scale+3,30*scale+1,3)),'literal product')


def corrupt():
    data=a.PROGRESS.read_bytes().splitlines(keepends=True)
    f=a.original()
    def reject(rows):
        try:
            a.residue(b''.join(rows),f)
        except ValueError:
            return
        raise ValueError('damaged progression accepted')
    reject(data[:-1])
    reject(data[:1]+data[2:3]+data[1:2]+data[3:])
    i=1
    row=list(map(int,data[i].split(b',')))
    row[-2:]=[Y-v for v in row[-2:]]
    require(row[-2]*row[-1]%Y==1,'negative control')
    reject(data[:i]+[(','.join(map(str,row))+'\n').encode()]+data[i+1:])


def outcomes(k):
    c,d,_=CASES[2]
    require((c,d)==(30030,959920164403200) and k==30*H,'constants')
    require(1000*c**4*Y<939*d*k**16 and c**4*Y>d*(29*H)**16,'threshold')
    require(902*Y<k**16<903*Y and k**15<Y,'weight')
    require(48**7*k**15>Y and 48**7*(29*H)**15<Y,'357 threshold')
    require(c**5>11042*d*48**2,'radical')
    rows=list(DictReader(ORDERS.read_text().splitlines()))
    original={s for r in rows for s in r['remaining_orders'].split()}
    canon={s for r in rows if r['original_50']=='1' for s in r['remaining_orders'].split()}
    require(len(rows)==81 and sum(int(r['original_50']) for r in rows)==50,'input scope')
    # Re-enumerate without the earlier table as a starting domain.
    retained=set()
    high=set()
    for w in words():
        floors=accumulate([max(k,h) for h in prior.floors(w,RULES)],max)
        if prod(h**e for h,e in zip(floors,w))>=Y:
            continue
        word=''.join(map(str,w))
        retained.add(word)
        if sum(e-2 for e in w)>=8:
            high.add(''.join(sorted(word)))
    require(retained==original and (len(retained),len(canon))==(422,200),'global orders')
    require(high==set('239 257 347 357'.split()),'high excess')
    require((len({''.join(sorted(w)) for w in retained}),len({''.join(sorted(w)) for w in canon}))
            ==(61,30),'global lists')
    trace=list(DictReader(OUTPUT.read_text().splitlines()))
    for key,count,after in [('S_band',17,13),('S_narrow',10,6)]:
        old={w for r in trace for w in r[key].split()}
        new={w for w in old if sum(int(e)-2 for e in w)<8}
        require(len(old)==count and len(new)==after and old-new==set('392 932 572 752'.split()),key)
        require(new&canon=={'283','823'},'canonical')
        if key=='S_narrow':
            require(new==set('237 273 327 372 283 823'.split()),'six')


def vertices(w,k):
    # In log coordinates fix all blocks but one at lower bounds.
    h=[]
    for j,e in enumerate(w):
        other=gcd(*(w[:j]+w[j+1:]))
        h.append(max([k]+[t for (d,r),t in RULES.items() if other%d==0 and e%d==r]))
    for mask in range(1<<(len(w)-1)):
        cuts=[0]+[i for i in range(1,len(w)) if mask>>(i-1)&1]+[len(w)]
        blocks=list(zip(cuts,cuts[1:]))
        v=[max(h[:j]) for i,j in blocks for _ in range(i,j)]
        for i,j in blocks:
            n=sum(w[i:j])
            u=prod(t**e for pos,(t,e) in enumerate(zip(v,w)) if pos<i or pos>=j)
            if u*v[i]**n>Y or (j<len(w) and u*v[j]**n<Y):
                continue
            yield prod(v[:i]+v[j:])**n*Y**(j-i),u**(j-i),n


def comparisons(lines):
    rows=list(DictReader(lines))
    source=list(DictReader(ORDERS.read_text().splitlines()))
    require(len(rows)==len(source)==81,'coverage')
    for row,old in zip(rows,source):
        require([row[x] for x in list(row)[:4]]==
                [old[x] for x in ('exponents','original_50','overall_decision','remaining_orders')],
                'unchanged global domain')
        for word in row['remaining_orders'].split():
            for j in (27,30):
                vs=list(vertices(tuple(map(int,word)),j*H))
                require(vs,'no vertex')
                for i,(col,m,lo,hi) in enumerate([('S3_half',3,500,2000),
                                                 ('S3_band',3,939,2000),
                                                 ('S4_band',4,939,847000)]):
                    pairs=[((1000*30030**m)**n*p**m,
                            (959920164403200*Y)**n*q**m,n) for p,q,n in vs]
                    hit=(any(x>=lo**n*y for x,y,n in pairs) and
                         any(x<=hi**n*y for x,y,n in pairs))
                    removed=(('2234',),('2234','25233','34233','43233'),
                             ('392','932','572','752'))[i]
                    require(hit==(word in row[col].split() or (j==27 and word in removed)),
                            ('vertex',word,j,col))
    require({w for r in rows for w in r['S4_narrow'].split()}==
            set('237 273 327 372 283 823'.split()),'six orders')


def second_controls():
    # Literal arithmetic progressions to 2^24, independently of interpolation.
    for start,s,n,v,_ in a.records(a.PROGRESS):
        if n!=2**24:
            continue
        r=1
        base=6*start*W+s
        for t in range(base,base+6*n,6*32):
            r=r*prod(range(t,t+6*32,6))%Y
        require(r==v,('second control',start,s))


if __name__=='__main__':
    a.check()
    check_radicals(check_archives())
    arithmetic()
    corrupt()
    outcomes(30*H)
    comparisons(orders.OUTPUT.read_text().splitlines())
    second_controls()
    print('30H data, reconstruction, controls and 422 orders checked.')
