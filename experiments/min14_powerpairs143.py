"""Fixed d=143. Archive, integer cutoffs, two-base obstruction and list audit.

The C++ computations establish the residues and coverage. This script checks
archives and consequences, comparing replays only when outputs are supplied.
"""
from collections import Counter
from csv import reader
from hashlib import sha256
from itertools import product
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

import min14_cosets143 as prior
from min14_base143 import partitions
from min14_factorial143 import BLOCK, direct_lists
from min14_twobase143 import two_bases
from min14_long143 import ARCHIVE, prefix, validate

ROOT = Path(__file__).resolve().parent
S = sum(factorial(i) for i in (14,17,24,143))
Y, REM = divmod(S,959920164403200)
U, K, K20 = 10**18, 27*BLOCK, 20*BLOCK
L, X = 446*U, 240000*U
TESTS = {**prior.ALL, (2,1):L, (9,2):X}
FILES = ['min14_square446.csv','min14_square446_bins.csv','min14_ninthbase143.csv']
DIGESTS = ('89f9934f71d6b8813266852137fcb27622dc239a6374a210690c37a127b37e7c','6745133703eb06d355c628067a91c6f533a8dc6a36d40ff6220778cdcd09ec5e','8233d6d326eb4ec881c907edbe1b53371ccd4657e2ec1268998313ecc5a71fb6')
PAIR_COUNTS = {(2,3):61,(2,5):13,(2,7):2,(3,4):7,(3,5):3,(3,7):1,(4,5):1}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def rows(path, names):
    with path.open() as f:
        r = reader(f)
        require(next(r,None)==names.split(),path.name)
        return [tuple(map(int,row)) for row in r]


def old_bins():
    # The first interval is recorded in min14_joint.md.
    result = [3245965]
    for t in ('square','upper','ninth','tail'):
        path = ROOT/f'min14_{t}143.csv'
        data = rows(path,'lower_exclusive upper_inclusive classes period through89 through139 pair_hits')
        for a,b,_,_,_,n,h in data:
            require(a==len(result)*U and b==a+U and h==0,t)
            result.append(n)
    require(len(result)==24 and sum(result)==77808230,'old intervals')
    return result


def check_scans(blocks, bins, ninth):
    data = rows(blocks,'first stop rows extra through139 hits')
    require(len(data)==71,'incomplete blocks')
    for i,(a,b,n,e,t,h) in enumerate(data):
        require((a,b)==(61*i,61*(i+1)) and n>t>0 and 0<=e<=n and h==0,('block',i))
    require(sum(r[2] for r in data)==15602932800,'CRT representatives')
    counts = rows(bins,'upper_in_1e18 through139')
    require(len(counts)==446 and all(i==j and n>0 for j,(i,n) in enumerate(counts,1)),'bins')
    require([n for _,n in counts[:24]]==old_bins(),'old scan overlap')
    total = sum(n for _,n in counts)
    require(total==sum(r[4] for r in data)==1445642501,'block/bin disagreement')
    data = rows(ninth,'d e limit_1e18 wrap left_classes right_classes pairs after_first '
                      'after_second through599 first_survivor divisors')
    require(len(data)==2,'incomplete ninth scan')
    for j,r in enumerate(data):
        require(r[:6]==(9,2,240000,j,50803200,50552832) and
                r[6]>r[7]>r[8]>0 and r[9:]==(0,0,0),('ninth wrap',j))
    require([sum(r[i] for r in data) for i in (6,7,8)]==
            [2402427902,266290997,29530018],'alternate ninth split')
    return total


def archives(replay):
    paths = [ROOT/f for f in FILES]
    total = check_scans(*paths)
    require(tuple(sha256(p.read_bytes()).hexdigest() for p in paths)==DIGESTS,'archive hash')
    if replay:
        require(len(replay)==3,'supply blocks, bins and ninth together')
        for p,q in zip(paths,replay):
            require(p.read_bytes()==Path(q).read_bytes(),('replay differs',p))
    require(validate()==27 and prior.K==K and prior.Y==Y and REM==0,'factorial data')
    require(sha256(prefix(ARCHIVE.read_bytes(),20)).hexdigest()==
            'ae1793da9a9583c41acd3f1543543b2ef63149e30a8239bdfeaa7ac74e793bbf','20H')
    prior.outputs()
    before = prior.classify()
    previous = prior.check_prior()
    require((ROOT/'min14_cosets143_lists.csv').read_text().splitlines()==
            list(prior.audit(before,previous)),'64-list input')
    return total,before


def cutoffs():
    # Exact greatest integers satisfying base * variable^e < Y.
    for base,e,last,lower in [(L**9,2,239801734495165083693054,X),
                              (X**2,9,445918097372911641006,L),
                              (K**6,7,445746695857124068897,L)]:
        require(base*last**e<Y<=base*(last+1)**e and last<lower,(e,last))
    require((445*U)**9*X**2<Y and (445*U)**7*K**6<Y,'lower endpoint contrast')
    require(K**6*L**7>Y and (26*BLOCK)**6*L**7<Y,'27H comparison')


def pair_bounds():
    # x and y can each be composite. No enumeration of prime lists here.
    prior.nonpowers()
    keep = set()
    tested = 0
    for m in range(2,8):
        for n in range(m+1,16-m):
            if gcd(m,n)!=1:
                continue
            tested += 1
            a = max([K]+[h for (d,e),h in TESTS.items() if n%d==0 and m%d==e])
            b = max([K]+[h for (d,e),h in TESTS.items() if m%d==0 and n%d==e])
            if a**m*b**n<Y:
                keep.add((m,n))
    require(tested==22 and keep==set(PAIR_COUNTS),'base pairs')
    return keep


def canonical():
    # Independent of the old tables. A prime power in A contributes twice
    # its multiplicity. All multiplicities in B are odd.
    require(K20**16>Y and K20**12*L**3>Y,'20H weight')
    require(Y%8==3 and pow(Y,10,31) not in (0,1),'nonpowers')
    require((841000*U)**3*(127*U)**8>Y and (127*U)**8*K20**6>Y,'A fourth')
    require((4000*U)**10*L**3>Y and (4000*U)**4*K20**6*L**3>Y,'A fifth or (2,3)')
    require(X**2*L**9>Y,'lone ninth')
    data = {}
    for b in [(1,), (1,1), (1,1,1), (1,1,1,1), (3,), (1,3)]:
        for w in range(1,(15-3*sum(b))//2+1):
            for a in partitions(w):
                if b==(3,) or (b==(1,) and (w>=6 or a in [(5,),(2,3)])):
                    continue
                if a in [(3,), (4,)]:
                    continue
                es = tuple(sorted([2*i for i in a]+[3*i for i in b]))
                require(es not in data,'canonical uniqueness')
                data[es] = a,b
    require(Counter(b for a,b in data.values())==
            {(1,):14,(1,1):9,(1,1,1):5,(1,1,1,1):1,(1,3):1},'B profiles')
    require({es for es,(a,b) in data.items() if max(b)>1}=={(2,3,9)},'nonsquarefree B')
    for es in data:
        M = max(es)
        # Only K20 and the square/cube bounds enter this radical estimate.
        factors = [K20]*len(es)
        for d,e,h in [(2,1,L),(3,2,127*U),(3,1,4000*U)]:
            ids = [i for i,v in enumerate(es) if v%d]
            if len(ids)==1 and es[ids[0]]%d==e:
                factors[ids[0]]=max(factors[ids[0]],h)
        require(Y*prod(z**(M-i) for z,i in zip(factors,es))>10**(51*M),('radical',es))
    return set(data)


def representations(es):
    # Work with labelled primes. One tuple of choices gives one integer pair.
    for m in range(2,8):
        for n in range(m+1,16-m):
            if gcd(m,n)!=1:
                continue
            choices = [[(i,(e-m*i)//n) for i in range(e//m+1) if (e-m*i)%n==0]
                       for e in es]
            for exps in product(*choices):
                require(all(m*i+n*j==e for (i,j),e in zip(exps,es)),'allocation')
                require(any(i for i,j in exps) and any(j for i,j in exps),'unit base')
                yield m,n,all(i*j==0 for i,j in exps)


def profile(live):
    # Count actual representations separately from the number of exponent pairs.
    result = {es:list(representations(es)) for es in live}
    require({(m,n) for ways in result.values() for m,n,coprime in ways}==set(PAIR_COUNTS),
            'realized pairs in the list')
    require(Counter((len(ways),sum(c for m,n,c in ways)) for ways in result.values())==
            {(1,0):13,(1,1):20,(2,0):2,(2,1):13,(2,2):8,(3,1):4,(3,2):1},'multiplicities')
    require({es for es,ways in result.items() if len(ways)==3}==
            {(2,7),(2,2,7),(2,5,6),(3,7),(4,5)},'three representations')
    require({es for es,ways in result.items() if any((m,n)==(2,3) and c for m,n,c in ways)}
            ==canonical(),'coprime assignments')
    return result


def table(before,live):
    result=profile(live)
    yield 'exponents,canonical_family,base_exponents_per_representation,representations,coprime,status'
    for es in sorted(before,key=lambda v:(len(v),v)):
        ways=result.get(es,[])
        label='open' if ways else ('ninth' if es==(2,9) else 'square')
        row=[' '.join(map(str,v)) for v in (es,prior.family(es))]
        row.append(' '.join(f'{m}+{n}' for m,n,c in ways))
        yield ','.join(row+[str(len(ways)),str(sum(c for m,n,c in ways)),label])


def audit(before):
    cutoffs()
    pairs = pair_bounds()
    # First the new square scan alone, then both new tests.
    intermediate=direct_lists(K,{**prior.ALL,(2,1):L})
    live=direct_lists(K,TESTS)
    require(intermediate<before and before-intermediate=={(2,4,7),(2,2,2,7)},'square step')
    require(live<intermediate and intermediate-live=={(2,9)},'ninth step')
    require({es for es in before if prior.cost(es,TESTS)<Y}==live,'older list comparison')
    from min14_factorial143 import TESTS as historical, ADDITIONS
    from min14_twobase143 import CASES
    strongest = {**historical,**{key:h for _,key,h in ADDITIONS},**TESTS}
    for d,e,h,_,_ in CASES:
        key=d,e%d
        strongest[key]=max(strongest.get(key,0),h*U)
    require(direct_lists(K,strongest)==live,'all prior bounds')
    require(len(live)==61 and len(set(map(prior.family,live)))==9,'final count')
    require({es for es in live if prior.family(es)==(2,3)}==canonical(),'canonical comparison')
    require({p:sum(two_bases(es,*p) for es in live) for p in pairs}==PAIR_COUNTS,'pair counts')
    require({es for es in live if two_bases(es,2,7)}=={(2,7),(2,2,7)},'square-seventh')
    require({es for es in live if max(es)>=8}=={(2,3,8),(2,3,9)},'high exponents')
    require({es for es in live if min(es)>=4}=={(4,5)},'four-full')
    return live


if __name__=='__main__':
    require(len(argv) in (1,4),'optional replay paths: square blocks, square bins, ninth')
    total,before=archives(argv[1:])
    live=audit(before)
    path=ROOT/'min14_powerpairs143_lists.csv'
    require(path.read_text().splitlines()==list(table(before,live)),'representation table')
    print('Three supplied C++ outputs matched' if len(argv)==4 else 'Archives only, C++ replays required')
    print('Through 139:',total,'including 77808230 in the first 24 intervals')
    print(len(live),'lists in nine families, 30 canonical square-cube cases, seven base pairs')
