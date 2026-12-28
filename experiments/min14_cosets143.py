"""d=143. Check archived outputs and rederive the list. Replay C++ separately."""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from itertools import combinations_with_replacement
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

ROOT = Path(__file__).resolve().parent
K, U = 27*2**44, 10**18
S = sum(factorial(i) for i in (14,17,24,143))
Y, REM = divmod(S,959920164403200)
START = {(2,1):24*U, (3,2):127*U, (5,1):6*U}
# (d,e): strict lower bound for z in Y = z^e * u^d.
DIRECT = {(8,3):841000*U, (6,5):1000000*U, (5,2):10*U, (7,5):100*U,
          (4,3):1800*U, (7,4):1000*U}
BATCH = {(4,1):110000*U, (5,4):2900*U}
CUBE = {(3,1):4000*U}
ALL = {**START,**DIRECT,**BATCH,**CUBE}
REMOVED = {(5,7),(4,7),(4,4,5),(4,5,5),(3,3,7),(3,4,6)}
HASHES = {
    'min14_cosets143.csv':'46814681232cb11299f1a71b7330f18b3a3257174080cd9fe2d2b8839a882693',
    'min14_double143.csv':'c436d41979d80ae00e55041ee25b2e3d3e9f958e234d2219096ca2f594c1486d',
    'min14_twocubes.csv':'c706c6bad7f30ead0c5a2ab33d0ca48384d78952f61b99357689e01fcd719af3',
}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    with path.open() as f:
        return list(DictReader(f))


def check_prior():
    from min14_long143 import validate
    from min14_frontier143 import frontier
    from min14_cube127 import verify, archive
    from min14_live143 import power_rows
    check(validate()==27 and verify(archive)==2443715316,'prior archives')
    power_rows(ROOT/'min14_high143.csv',{(5,1):6*U},historical=True)
    base = {es for es,g,status in frontier() if status=='open'}
    check(len(base)==74,'prior frontier')
    table = read(ROOT/'min14_cube127_lists.csv')
    prior = {tuple(map(int,r['exponents'].split())) for r in table if r['status']=='open'}
    check(len(table)==74 and len(prior)==72 and prior==base-{(3,5,6),(3,3,3,5)},'prior lists')
    from min14_twobase143 import SCAN,LISTS,check_scan,analyze
    check_scan(SCAN)
    check(LISTS.read_text().splitlines()==analyze(),'two-base table')
    now={tuple(map(int,r['exponents'].split())) for r in read(LISTS) if r['status']=='open'}
    check(len(now)==70 and now==prior-{(3,8),(5,6)},'two-base results')
    return now


def nonpowers():
    check(REM==0 and gcd(Y,S//Y)==1 and K**15<Y<K**16,'weight')
    for d,p in [(2,13),(3,31),(5,31),(7,29),(11,23),(13,53)]:
        check(all(p%i for i in range(2,p)) and (p-1)%d==0,'small prime')
        check(pow(Y,(p-1)//d,p) not in (0,1),('perfect power',d))


def verify_example(d,e,z):
    # Independently test the first local survivor at each wrap, if present.
    check(0<z<=ALL[d,e] and Y%z!=0, ('divisor',d,e,z))
    ms = [p for p in range(2,600) if all(p%i for i in range(2,p))]
    ms.extend({4:[16],5:[25],6:[8,9],7:[49],8:[32]}[d])
    for m in ms:
        check(gcd(z,m)==1 and (Y*pow(z,-e,m))%m in
              {pow(a,d,m) for a in range(m) if gcd(a,m)==1}, ('local class',d,e,m,z))


def powers(path,spec,mid):
    rows=read(path)
    keys=[(d,e,h//U,j) for (d,e),h in spec.items() for j in (0,1)]
    check([tuple(int(r[k]) for k in ('d','e','limit_1e18','wrap')) for r in rows]==keys,'wraps')
    for r,(d,e,h,j) in zip(rows,keys):
        counts=[int(r[k]) for k in ['pairs',*mid,'through599','divisors']]
        check(counts==sorted(counts,reverse=True) and counts[-1]==0,'filter counts')
        z=int(r['first_survivor'])
        check((z>0)==(counts[-2]>0),'example coverage')
        if z:
            verify_example(d,e,z)
    return rows


def cubic(path):
    rows=read(path)
    check(len(rows)==127,'incomplete slices')
    for i,r in enumerate(rows):
        e,a,b,n,m,h=map(int,r.values())
        check((e,a,b)==(1,139*i,139*(i+1)) and n>m>0 and h==0,'cube slice')
    check(sum(int(r['rows']) for r in rows)==9792921600,'left classes')
    return sum(int(r['through229']) for r in rows)


def outputs():
    for name,expected in HASHES.items():
        check(sha256((ROOT/name).read_bytes()).hexdigest()==expected,name)
    a=powers(ROOT/'min14_cosets143.csv',DIRECT,['after_first','after_second'])
    b=powers(ROOT/'min14_double143.csv',BATCH,['after_five'])
    c=cubic(ROOT/'min14_twocubes.csv')
    check(int(a[5]['through599'])==1 and int(a[5]['first_survivor'])==5671164619773624577,
          'fifth power positive control')
    check(c==932629937,'through 229')
    return sum(int(r['through599']) for r in a+b),c


def floors(es,tests):
    result=[K]*len(es)
    for (d,e),h in tests.items():
        outside=[i for i,v in enumerate(es) if v%d]
        if len(outside)==1 and es[outside[0]]%d==e:
            i=outside[0]
            result[i]=max(result[i],h)
    return result


def cost(es,tests):
    return prod(h**e for e,h in zip(es,floors(es,tests)))


def family(es):
    return tuple(sorted({next(p for p in range(2,e+1) if e%p==0) for e in es}))


def classify():
    nonpowers()
    raw={es for n in range(2,8) for es in combinations_with_replacement(range(2,14),n)
         if sum(es)<=15 and gcd(*es)==1}
    check(len(raw)==108,'initial lists')
    live={es for es in raw if cost(es,ALL)<Y}
    check(Counter(map(min,live))=={2:50,3:13,4:1},'minimum exponent')
    check({es for es in live if min(es)>=4}=={(4,5)},'four-full')
    check(Counter(map(len,live))=={2:8,3:22,4:21,5:10,6:3},'distinct primes')
    check(len(set(map(family,live)))==9,'families')
    ab={es for es in live if family(es)==(2,3)}
    check(len(ab)==31 and {es for es in ab if 2 not in es}==
          {(3,4),(3,3,4),(3,4,4),(3,3,3,4),(3,3,4,4)},'square-cube')
    check(all(all(e==3 for e in es if e%2) for es in ab if 2 not in es),'B squarefree')
    check({es for es in ab if 9 in es}=={(2,9),(2,3,9)},'ninth')
    check(Counter(tuple(e//3 for e in es if e%2) for es in ab)==
          {(1,):14,(1,1):9,(1,1,1):5,(1,1,1,1):1,(3,):1,(1,3):1},'B partitions')
    q=3987914153052456386916
    check((24*U)**3*q**4*K**6<Y<=(24*U)**3*(q+1)**4*K**6,'fourth-power cutoff')
    return live


def check_bases(live,pairs,two_bases):
    # Work prime by prime even if the two bases are not coprime.
    check(max(map(max,live))==9,'maximum exponent')
    for m,n in pairs:
        if n<4:
            continue
        for es in live:
            if not two_bases(es,m,n):
                continue
            x,y=[],[]
            for e in es:
                choices=[(i,(e-m*i)//n) for i in range(e//m+1) if (e-m*i)%n==0]
                check(len(choices)==1,('uniqueness',m,n,e))
                i,j=choices[0]
                x.append(i)
                y.append(j)
            check(1<=sum(y)<=2 and max(y)==1,('larger exponent',m,n,es))
            check(sum(min(i,j) for i,j in zip(x,y))<=1,('common factors',m,n,es))
            if m>=3:
                check(max(x)==1 and 1<=sum(x)<=3,('squarefree bases',m,n,es))
            if m>=4 or (m,n)==(3,7):
                check(es==(m,n) and sum(x)==sum(y)==1,('prime bases',m,n,es))


def audit(live,prior):
    from min14_factorial143 import direct_lists,TESTS,ADDITIONS
    from min14_twobase143 import CASES,two_bases
    # Use all established floors in the exported table, including the ninth test.
    strongest = {**TESTS,**{key:h for _,key,h in ADDITIONS},**ALL}
    for d,e,h,_,_ in CASES:
        k=d,e%d
        strongest[k]=max(strongest.get(k,0),h*U)
    check(direct_lists(K,strongest)==live,'full floors')
    pairs = {(m,n):sum(two_bases(es,m,n) for es in live)
             for m in range(2,8) for n in range(m+1,16-m) if gcd(m,n)==1}
    check({k:v for k,v in pairs.items() if v}==
          {(2,3):64,(2,5):16,(2,7):5,(2,9):1,(3,4):7,(3,5):3,(3,7):1,(4,5):1},'base pairs')
    check_bases(live,pairs,two_bases)
    check(live==direct_lists(K,ALL) and live<prior and prior-live==REMOVED,'independent lists')
    stages=[('direct',DIRECT),('fourth_fifth',BATCH),('cube',CUBE)]
    tests=dict(START)
    opened=prior
    lost={}
    for (stage,rules),count in zip(stages,(68,66,64)):
        tests.update(rules)
        keep={es for es in opened if cost(es,tests)<Y}
        check(len(keep)==count,stage)
        for es in opened-keep:
            lost[es]=stage
        opened=keep
    check(opened==live,'ordered test')
    yield 'exponents,canonical_family,strict_prime_floors_in_exponent_order,two_base_pairs,status'
    for es in sorted(prior,key=lambda t:(len(t),t)):
        words=[' '.join(map(str,v)) for v in (es,family(es),floors(es,strongest))]
        words.append(' '.join(f'{m}+{n}' for m,n in pairs if two_bases(es,m,n)))
        yield ','.join(words+[lost.get(es,'open')])


if __name__=='__main__':
    check(len(argv) in (1,4),'optional replay paths: cosets, double, cube')
    live=classify()
    prior=check_prior()
    candidates,through=outputs()
    if len(argv)==4:
        for name,path in zip(HASHES,argv[1:]):
            check((ROOT/name).read_bytes()==Path(path).read_bytes(),('replay differs',name))
    check((ROOT/'min14_cosets143_lists.csv').read_text().splitlines()==list(audit(live,prior)),'table')
    print('C++ files compared' if len(argv)==4 else 'Archive only, C++ replay required')
    print('Post-filter candidates checked for divisibility:',candidates)
    print('Cubic candidates through 229:',through)
    print('64 lists in 9 families, 31 square-cube cases. Four-full would force (4,5).')
