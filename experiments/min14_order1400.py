"""At d=143 check the new square and fifth-power scans and the ordered exponents."""
from collections import Counter
from csv import DictReader, reader
from hashlib import sha256
from itertools import accumulate, permutations
from math import factorial, gcd, isqrt, prod
from pathlib import Path
from sys import argv

import min14_balance143 as old
from min14_long143 import ARCHIVE, prefix, validate
from min14_order143 import K, NEW, TABLE, Y, Z, allocations, prior, require
from min14_sum143 import iroot

ROOT=Path(__file__).resolve().parent
BLOCKS=ROOT/'min14_square1400.csv'
BINS=ROOT/'min14_square1400_bins.csv'
FIFTH=ROOT/'min14_order5.csv'
HITS=ROOT/'min14_order5_hits.csv'
ORDERS=ROOT/'min14_order1400.csv'
U=10**18
L=1400*U
F=220*U
RULES={**NEW,(2,1):L,(5,2):F}
BHEAD='first,stop,rows,extra,through139,hits'
IHEAD='upper_in_1e18,through139'
FHEAD='swap,wrap,left_classes,right_classes,pairs,after_five,through599,first_survivor,divisors'
HHEAD='lower_units,upper_units,x,first_rejecting_prime_after_599'
CUTS=[(0,100),(100,220)]


def rows(path,header):
    with Path(path).open() as stream:
        head,*body=reader(stream)
    require(head==header.split(','),('header',path))
    require(all(len(r)==len(head) for r in body),('columns',path))
    return [tuple(map(int,r)) for r in body]


def text(header,data):
    return '\n'.join([header]+[','.join(map(str,r)) for r in data])+'\n'


def square(blocks,bins):
    original=rows(ROOT/'min14_square446.csv',BHEAD)
    require(len(blocks)==len(original)==71,'all blocks')
    for i,(r,s) in enumerate(zip(blocks,original)):
        a,b,n,extra,t,h=r
        require(r[:3]==s[:3] and (a,b)==(61*i,61*(i+1)) and
                n>t>0 and extra==(903 if i==37 else 0) and h==0,('block',i))
    require(sum(r[2] for r in blocks)==15602932800,'left classes')
    require(len(bins)==954 and all(i==j and t>0 for j,(i,t) in enumerate(bins,447)),'bins')
    require(sum(r[4] for r in blocks)==sum(r[1] for r in bins)==3092129856,'through 139')
    prev=rows(ROOT/'min14_square446_bins.csv',IHEAD)
    require(len(prev)==446 and sum(t for _,t in prev+bins)==4537772357,'joined counts')


def merge(paths):
    # Accept one complete run or several contiguous ranges of whole blocks.
    require(len(paths)>0 and len(paths)%2==0,'supply block and bin files in pairs')
    blocks=[]
    totals=[0]*1400
    for output,counts in zip(paths[::2],paths[1::2]):
        part=rows(output,BHEAD)
        bins=rows(counts,IHEAD)
        require(part and len(bins)==1400 and sum(t for _,t in bins)==sum(r[4] for r in part),
                ('partial counts',output))
        for j,(i,t) in enumerate(bins):
            require(i==j+1 and t>=0 and (i>446 or not t),('bin',i))
            totals[j]+=t
        blocks.extend(part)
    extension=list(enumerate(totals[446:],447))
    square(blocks,extension)
    return text(BHEAD,blocks),text(IHEAD,extension)


def witnesses():
    # Check the exact local equation, including modulus 25, for every survivor.
    out={}
    for p in range(2,642):
        if p==25 or all(p%i for i in range(2,isqrt(p)+1)):
            require(Y%p and gcd(Y,p)==1,p)
            out[p]={Y*pow(i,-5,p)%p for i in range(1,p) if gcd(i,p)==1}
    return out


def reject(x,local):
    require(Y%x!=0,('divisor',x))
    p=next((m for m,s in local.items() if x*x%m not in s),None)
    require(p in (601,631,641),('local condition',x,p))
    return p


def fifth(batch,hits):
    require(len(batch)==8 and len(hits)==16,'two fifth-power sweeps')
    local=witnesses()
    require(sorted(set(hits))==hits,'sorted distinct hits')
    for j,(lo,hi) in enumerate(CUTS):
        found=[x for a,b,x,p in hits if (a,b)==(lo,hi)]
        require(len(found)==[5,11][j] and all(lo*U<x<=hi*U for x in found),'hit interval')
        for i in range(4):
            a,b,swap,wrap,n,m,pairs,after,count,example,divisors=batch[4*j+i]
            require((a,b,swap,wrap)==(lo,hi,i//2,i%2),'coverage')
            sizes=(73543680,75479040)
            require((n,m)==(sizes[::-1] if swap else sizes),'CRT sizes')
            require(pairs>after>count>=0 and not divisors and
                    (example in found if count else not example),'counts')
            require((pairs,after,count)==batch[4*j+wrap][6:9],'swapped pass')
        totals=tuple(sum(r[k] for r in batch[4*j:4*j+2]) for k in (6,7,8))
        require(totals==[(17401164425,5467479,5),(20881088591,6562646,11)][j],'totals')
    for a,b,x,p in hits:
        require(p==reject(x,local),'extra prime')
    require([x for a,b,x,p in hits if x<=10*U]==[5671164619773624577],'old fifth test')


def compare5(paths):
    require(len(paths)==4,'supply both batch and scalar runs')
    data,found=[],[]
    local=witnesses()
    for (lo,hi),batch,control in zip(CUTS,paths[::2],paths[1::2]):
        part=rows(batch,FHEAD)
        data.extend((lo,hi)+r for r in part)
        head,counts,*values=Path(control).read_text().splitlines()
        require(head=='pairs,after_five,through599','scalar header')
        require(list(map(int,counts.split(',')))==[sum(r[k] for r in part[:2]) for k in (4,5,6)]
                and int(counts.split(',')[-1])==len(values),'scalar counts')
        for x in map(int,values):
            found.append((lo,hi,x,reject(x,local)))
    fifth(data,found)
    return text('lower_units,upper_units,'+FHEAD,data),text(HHEAD,found)


def inequalities():
    require(Y*959920164403200==sum(factorial(i) for i in (14,17,24,143)),'factorial sum')
    require(K==27*2**44 and Z==6500*U and NEW[2,1]==446*U and NEW[5,2]==10*U,'old bounds')
    for factor,n,t in [(Z**2,9,994359705952281056666),
                       (1,11,1398919032819506396694),(1,12,24190408226032532129)]:
        require(factor*t**n<=Y-1<factor*(t+1)**n,('cut',n))
    require(Z**2*L**9>Y and L**11>Y and F**12>200**5*Y,'crossings')
    require((1398*U)**11<Y and (219*U)**12<200**5*Y,'integer unit thresholds')
    require(1000**2*L**11>1004**2*Y,'square-cube comparison')
    require((L*K**2)**6>10**70*Y and K**16<200*Y,'ratio band')
    require(10**119*Y<K**24<10**490*Y and 167*Y<K**16,'nested ranges')
    cap=838013969016486744381
    require(Z**2*L**3*cap**6<Y<=Z**2*L**3*(cap+1)**6 and
            5*cap<3*L and 31*cap<4*Z and cap<K**2,'sixth power')
    require(8848685747**2*Y<(L*K**2)**5<8848685748**2*Y,'second assignment')


def report():
    require(old.TABLE.read_text().splitlines()==old.report(),'prior assignments')
    original={r['exponents'].replace(' ',''):r['decision']
              for r in DictReader(TABLE.read_text().splitlines())}
    live={r['exponents']:r for r in DictReader(old.ORDERS.read_text().splitlines())}
    require(len(original)==50 and len(live)==61 and
            {k for k,d in original.items() if d=='open'}==
            {k for k,r in live.items() if r['canonical_23']=='1'},'canonical lists')
    old_status={(r['increasing_order'],r['y_exponents']):r['comparison']
                for r in DictReader(old.TABLE.read_text().splitlines())}
    require(len(old_status)==450,'old pairs')
    yield ('exponents,original_50,overall_decision,prime_floors_exclusive,'
           'newly_excluded_orders,remaining_orders,remaining_middle_orders')
    lost=set()
    raised=set()
    counts=Counter()
    middle=set()
    for code in sorted(original.keys()|live.keys(),key=lambda s:(len(s),s)):
        row=[code,str(int(code in original)),original.get(code,'open')]
        if code not in live:
            yield ','.join(row+['']*4)
            continue
        es=tuple(map(int,code))
        h=prior.floors(es,RULES)
        if h!=prior.floors(es,NEW):
            raised.add(code)
        left=set()
        mids=set()
        for w in set(permutations(es)):
            floors=accumulate(prior.floors(w,RULES),max)
            if prod(t**e for e,t in zip(w,floors))>=Y:
                continue
            name=''.join(map(str,w))
            left.add(name)
            for js in allocations(w):
                xs=tuple((e-3*j)//2 for e,j in zip(w,js))
                status=old_status[name,''.join(map(str,js))]
                if all(i>=j for i,j in zip(xs,js)):
                    require(status!='large_y','divisibility direction')
                    status='large_x'
                if status=='middle':
                    require(max(js)==1 and any(e==3 for e in es),'pure cube')
                    require(name not in mids,'unique assignment')
                    mids.add(name)
                    middle.add(code)
                counts['all',status]+=1
                if code in original and js==old.canonical_cube(w):
                    counts['canonical',status]+=1
        prev=set(live[code]['remaining_orders'].split())
        require(left and left<=prev,code)
        gone=prev-left
        lost.update(gone)
        counts['orders',code in original]+=len(left)
        yield ','.join(row+[' '.join(map(str,h))]+[' '.join(sorted(s)) for s in (gone,left,mids)])
    require(lost==set('362 3224 3242 3422 32222 722 524 542 5222 255'.split()),'removed')
    require((len(raised),len(raised&original.keys()))==(22,12),'raised')
    require((counts['orders',True],counts['orders',False])==(200,222),'prime orders')
    for key,target in [('all',[203,176,60]),('canonical',[101,65,34])]:
        require([counts[key,s] for s in ('large_x','large_y','middle')]==target,key)
    require(len(middle)==14 and len(middle&original.keys())==10,'middle lists')


def check(paths):
    require(not paths or len(paths)>=7,'long output, four fifth-power files and square files')
    require(validate(replay=Path(paths[0]) if paths else None)==27,'27H')
    require(sha256(prefix(ARCHIVE.read_bytes(),20)).hexdigest()==
            'ae1793da9a9583c41acd3f1543543b2ef63149e30a8239bdfeaa7ac74e793bbf','20H')
    square(rows(BLOCKS,BHEAD),rows(BINS,IHEAD))
    fifth(rows(FIFTH,'lower_units,upper_units,'+FHEAD),rows(HITS,HHEAD))
    if paths:
        for f,contents in zip((FIFTH,HITS,BLOCKS,BINS),compare5(paths[1:5])+merge(paths[5:])):
            require(f.read_text()==contents,('raw output',f))
    inequalities()
    require(ORDERS.read_text().splitlines()==list(report()),'order table')


if __name__=='__main__':
    check(argv[1:])
    print('All supplied replays matched' if len(argv)>1 else 'Archive only. Replay the C++ scans separately.')
    print('61 lists, 432 -> 422 prime orders. Canonical 30, 205 -> 200.')
    print('Balanced range retains 14 lists in 60 orders. No global list removed.')
