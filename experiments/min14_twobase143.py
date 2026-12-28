"""Exact two-base consequences for d=143. Replay the C++ scans separately."""
from csv import reader, DictReader
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

from min14_cap143 import floors
from min14_cube127 import K, Z, verify, archive
from min14_frontier143 import (ROOT, R, UNIT, TESTS, ADDITIONS, counts,
                               direct_lists, signature, require, frontier)
from min14_base143 import derive
from min14_live143 import arithmetic

SCAN = ROOT/'min14_twobase143.csv'
LISTS = ROOT/'min14_twobase143_lists.csv'
# q, e, inclusive limit / 10^18, progressions, after masks
CASES = [(9,2,1400,340623360,560247),
         (8,3,841000,1425029760,18824380),
         (6,5,100000,345945600,8350255),
         (5,6,40,1006387200,16464514)]


def check_scan(path):
    with path.open() as f:
        rows = reader(f)
        require(next(rows)==['q','e','limit_e18','first','stop','after_masks','hits'],'header')
        data = [tuple(map(int,row)) for row in rows]
    require(len(data)==64,'incomplete scan')
    for j,(q,e,h,n,total) in enumerate(CASES):
        chunk,r = divmod(n,16)
        require(r==0,'division')
        block = data[16*j:16*j+16]
        for i,row in enumerate(block):
            require(len(row)==7 and row[:5]==(q,e,h,i*chunk,(i+1)*chunk) and
                    0<row[5] and row[6]==0,row)
        require(sum(row[5] for row in block)==total,'masked count')


def two_bases(es,m,n):
    # Multiplicities may overlap. Each exponent must be in m*N + n*N.
    return all(any((e-i*m)%n==0 for i in range(e//m+1)) for e in es)


def table(old,new):
    yield 'exponents,canonical_family,two_base_pairs,status'
    for es in sorted(old,key=lambda t:(len(t),t)):
        pairs = ' '.join(f'{m}+{n}' for m in range(2,8) for n in range(m+1,16-m)
                         if gcd(m,n)==1 and two_bases(es,m,n))
        label = 'open' if es in new else 'excluded'
        yield ','.join((' '.join(map(str,es)),' '.join(map(str,signature(es))),pairs,label))


def analyze():
    arithmetic()
    require(sum(factorial(i) for i in (14,17,24,143))==959920164403200*R,'sum')
    require(verify(archive)==2443715316 and Z==127*UNIT,'cube archive')
    require(K**15<R<K**16,'weight')
    for e,h,bound in [(3,127,840290654807674010924290),
                      (6,100000,39867566570606443130),
                      (9,1400,1398678931258800251331)]:
        c = (h*UNIT)**(11-e)
        require(c*bound**e<R<=c*(bound+1)**e,e)
    require(Z**8*(841000*UNIT)**3>R and (100000*UNIT)**5*(40*UNIT)**6>R,'exclusions')
    require((1400*UNIT)**11>R and (24*UNIT)**9*K**4>R,'ninth order')
    rules = {**TESTS, **{key:h for _,key,h in ADDITIONS}, (2,1):24*UNIT, (3,2):Z}
    old = direct_lists(K,rules)
    require(old=={es for es,g,t in frontier() if t=='open'}-{(3,5,6),(3,3,3,5)},'previous')
    with (ROOT/'min14_cube127_lists.csv').open() as f:
        prior = [tuple(map(int,r['exponents'].split())) for r in DictReader(f) if r['status']=='open']
    require(len(prior)==len(old)==72 and set(prior)==old,'archive')
    updated = {**rules,**{(q,e%q):h*UNIT for q,e,h,_,_ in CASES}}
    new = direct_lists(K,updated)
    require(old-new=={(3,8),(5,6)} and counts(new)==(70,32,10),'new lists')
    ab = {tuple(sorted([2*i for i in a]+[3*i for i in b])) for a,b in derive() if a!=(4,)}
    require(ab=={es for es in new if signature(es)==(2,3)},'coprime family')
    require({es for es in new if 8 in es}=={(2,3,8)},'eighth')
    # For M=max(es), rad(Y)^M = Y times the complementary prime powers.
    for es in ab:
        m = max(es)
        low = R*prod(h**(m-e) for e,h in zip(es,floors(es,K,{(2,1):24*UNIT,(3,2):Z,(9,2):1400*UNIT})))
        target = 195*10**40 if es==(2,9) else 10**51
        require(low>target**m,('radical',es))
    require((3*10**48)**2*(24*UNIT)**7>R,'radical upper bound for (2,9)')
    pairs = {(m,n):{es for es in new if two_bases(es,m,n)}
             for m in range(2,8) for n in range(m+1,16-m) if gcd(m,n)==1}
    require({k:len(v) for k,v in pairs.items() if v}==
            {(2,3):70,(2,5):20,(2,7):6,(2,9):1,(3,4):10,(3,5):3,
             (3,7):2,(4,5):3,(4,7):1,(5,7):1},'two-base counts')
    require(pairs[2,9]=={(2,9)},'ninth')
    return list(table(old,new))


if __name__=='__main__':
    require(len(argv) in (1,2),'optional path to C++ output')
    check_scan(SCAN)
    if len(argv)==2:
        require(Path(argv[1]).read_bytes()==SCAN.read_bytes(),'replay mismatch')
    require(LISTS.read_text().splitlines()==analyze(),'list archive')
    print('70 lists, 32 canonical square-cube cases, 10 families')
    print('C++ replay matched' if len(argv)==2 else 'Archives only, no C++ replay supplied')
