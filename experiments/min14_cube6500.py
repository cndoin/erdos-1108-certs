"""d=143. Verify mode 2 and compare two derivations of the canonical family."""
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
from sys import argv

from min14_cube127 import allocations
from min14_frontier143 import frontier
from min14_powerpairs143 import L, X, canonical
from min14_radical143 import (K, ROOT, RULES, U, Y, check_archives, check_radicals,
                              direct_lists, lower_power, prior, require, rows)

Z = 6500*U
NEW = {**RULES,(3,2):Z}
STEPS = [('square',(2,1)),('cube2',(3,2)),('cube1',(3,1)),('ninth',(9,2))]
SCAN = ROOT/'min14_cube6500.csv'
TABLE = ROOT/'min14_cube6500_lists.csv'


def check_scan(path):
    data = rows(path,'e first stop rows through229 hits')
    require(len(data)==127,'incomplete mode 2')
    for i,(e,a,b,n,t,h) in enumerate(data):
        require((e,a,b)==(2,139*i,139*(i+1)) and n>t>0 and h==0,('slice',i))
    require(sum(r[3] for r in data)==9792921600,'left classes')
    require(sum(r[4] for r in data)==1515515507,'through 229')
    require(sha256(path.read_bytes()).hexdigest()=='27e6813001d7618bfa14f9493f724f547f49c2cd5c80ab6963a43b13a1b8f930','scan digest')


def ratio(es):
    # b is squarefree, Y = a^2 b^3, C = rad(Y)/b.
    # Prime exponents of a/C^2 are (e-3)/2 for odd e and e/2 - 2 otherwise.
    # To bound a/C^2, cancel a rational power of Y and use the prime floors.
    ds = [(e-3)//2 if e%2 else e//2-2 for e in es]
    hs = prior.floors(es,NEW)
    if not any(ds):
        return 'equal'
    if max(es)<=6:
        # Prove (4a/C^2)^n < 1 with n=6, or directly for e <= 4.
        n,k = (6,1) if 6 in es else (1,0)
        weights = [k*e-n*d for e,d in zip(es,ds)]
        require(min(weights)>=0 and 4**n*Y**k<prod(h**w for h,w in zip(hs,weights)),es)
        return 'below_1/4'
    # (a/C^2)^2 Y has nonnegative exponents for both remaining lists.
    factor = {(2,3,8):539,(2,3,9):6141761902043643}[es]
    weights = [e+2*d for e,d in zip(es,ds)]
    require(min(weights)>=0 and prod(h**w for h,w in zip(hs,weights))>factor**2*Y,es)
    return 'above_'+str(factor)


def family_audit(live):
    require(NEW[2,1]==L and NEW[9,2]==X and NEW[3,1]==4000*U,'input bounds')
    original = {es for es,g,_ in frontier() if g==(2,3)}
    require(len(original)==50,'historical count')
    # In parallel start from scratch, with all nonconstant primitive lists of
    # weight <= 15 in the canonical family. No older coset tests are needed.
    direct = {es for es in direct_lists(K,{}) if prior.family(es)==(2,3)}
    require(len(direct)==48 and len(direct-original)==5,'weight enumeration')
    excluded = {}
    rules = {}
    left = original
    for (label,key),n,m in zip([('weight',None)]+STEPS,[43,33,32,31,30],[48,35,33,31,30]):
        if key:
            rules[key]=NEW[key]
        current = {es for es in left if prior.cost(es,rules)<Y}
        for es in left-current:
            excluded[es]=label
        left=current
        direct={es for es in direct_lists(K,rules) if prior.family(es)==(2,3)}
        require((len(left),len(direct))==(n,m) and left<=direct,label)
    require(left==direct==canonical()=={es for es in live if prior.family(es)==(2,3)},'family')
    require(Counter(ratio(es) for es in left)==
            {'equal':5,'below_1/4':23,'above_539':1,'above_6141761902043643':1},'gap')
    require(Z**8*L**3>4**6*Y and (127*U)**8*L**3<Y,'sixth-power threshold')
    require(539**2*Y<K**12*L**3<540**2*Y and K**16>167*Y,'high exponents')
    r=39347087353169811488472052229751214538876236345353382
    require(r**9<Y*Z**7*K**6<(r+1)**9,'radical cutoff')
    for es in left:
        m,v=lower_power(es,NEW)
        require(v**9>=(Y*Z**7*K**6)**m,('radical',es))
        if max(es)<=6:
            require(v**4>=(Y*L)**m,('fourth',es))
    return original,excluded


def large_exponents(live):
    # If r has exponent e, the largest other prime exceeds H. The product
    # of all other prime powers exceeds D. Thus (H/r)^e > D H^e / Y.
    margins = {(2,3,6):4, (2,2,3,6):97, (2,3,3,6):98464, (2,5,6):9595,
               (2,3,8):969, (2,3,9):510032}
    require({es for es in live if set(es)&{6,8,9}}==set(margins),'high lists')
    for es,c in margins.items():
        e=es[-1]
        require(not set(es[:-1])&{6,8,9},es)
        hs=prior.floors(es,NEW)[:-1]
        D=prod(h**j for h,j in zip(hs,es[:-1]))
        require(c**e*Y<D*max(hs)**e<(c+1)**e*Y,('separation',es))


def assignments(live):
    require(direct_lists(K,NEW)==live,'61 lists')
    raised = {es for es in live if prior.floors(es,NEW)!=prior.floors(es,RULES)}
    single,top = set(),set()
    count=0
    for es in live:
        for b in allocations(es):
            count+=1
            a=tuple((e-3*j)//2 for e,j in zip(es,b))
            require(all(i>=0 and 2*i+3*j==e for i,j,e in zip(a,b,es)),es)
            if sum(a)==1:
                single.add(es)
            require(sum(b)<=4,es)
            if sum(b)==4:
                require(sum(a)==1 and b[a.index(1)]==0,es)
                top.add(es)
    require(count==67 and single==raised and len(single)==9,'prime floors')
    require({es for es in raised if prior.family(es)!=(2,3)}=={(3,5),(3,3,5)},'outside family')
    require(top=={(2,3,9),(2,3,3,6),(2,3,3,3,3)},'four factors')
    require(708**3*Y<Z**5*K**9<709**3*Y,'separation')
    for k,e,v in [(9,3,9174445637103055909),(3,9,12744290412359164)]:
        require(Z**2*K**k*v**e<Y<=Z**2*K**k*(v+1)**e,('prime cutoff',v))
    return raised


def report(live):
    original,excluded = family_audit(live)
    raised=assignments(live)
    large_exponents(live)
    yield 'exponents,decision,prime_floors_exclusive,a_over_C_squared,raised_by_cube2'
    for es in sorted(original,key=lambda x:(len(x),x)):
        label=' '.join(map(str,es))
        if es in excluded:
            yield f'{label},{excluded[es]},,,'
        else:
            bounds=' '.join(map(str,prior.floors(es,NEW)))
            yield f'{label},open,{bounds},{ratio(es)},{int(es in raised)}'


if __name__=='__main__':
    require(len(argv) in (1,2),'optional mode 2 replay path')
    check_scan(SCAN)
    if len(argv)==2:
        require(SCAN.read_bytes()==Path(argv[1]).read_bytes(),'mode 2 replay')
    live=check_archives()
    check_radicals(live)
    require(TABLE.read_text().splitlines()==list(report(live)),'50-list table')
    print('Mode 2 output matched' if len(argv)==2 else 'Archive only, replay mode 2 separately')
    print('61 lists, 67 square-cube assignments, 9 higher prime bounds including 7 canonical')
    print('Original 50 canonical lists: 20 previously excluded, 30 open with gap counts 23/5/2')
