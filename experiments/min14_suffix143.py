"""One inequality per discarded prime order for coprime A^2 B^3 at d=143.

Standard library only. The structural derivation does not read an earlier list.
Verify the numerical inputs with the linked C++ replays in min14_suffix143.md.
"""
from collections import Counter
from csv import DictReader, reader
from hashlib import sha256
from math import factorial
from pathlib import Path
from sys import argv

ROOT=Path(__file__).resolve().parent
U=10**18
K=192*2**44
S=sum(map(factorial,(14,17,24,143)))
D=959920164403200
Y=S//D
# (modulus, exceptional residue, lower bound in units of U).
RULES=((2,1,1400),(3,2,135000),(3,1,182126))
CUTS={10:(0,0,10),11:(11,9,8),12:(9,7,6),13:(6,5,4),14:(3,2,2)}
WITNESSES=ROOT/'min14_suffix143.csv'
DIGESTS={
    'exact143_factorials':'0e559fad0cca5f5a40c3bbbd18c6af00bab7db7f8d13998cdac7ada7f9e76781',
    'square446':'89f9934f71d6b8813266852137fcb27622dc239a6374a210690c37a127b37e7c',
    'square1400':'9e62465871b1c72770f0546cc49c445cab0f56dd52350a78467cf6f99344f0ce',
    'twocubes':'c706c6bad7f30ead0c5a2ab33d0ca48384d78952f61b99357689e01fcd719af3',
    'cube6500':'27e6813001d7618bfa14f9493f724f547f49c2cd5c80ab6963a43b13a1b8f930',
    'cubetail143_prefix':'5e09a9b01b2017097c91adf149ad3c61696a4a02fcd5380409466cf189b19596',
    'fourcube143_prefix':'7a801e7d8038b5e3d9e17eb781032d1aff0fdffe5522d77211f38414e0f35172',
}


def require(ok,why):
    if not ok:
        raise ValueError(why)


def records(name):
    data=(ROOT/('min14_'+name+'.csv')).read_bytes()
    require(sha256(data).hexdigest()==DIGESTS[name],name)
    return [tuple(map(int,row)) for row in list(reader(data.decode('ascii').splitlines()))[1:]]


def inputs():
    facts=records('exact143_factorials')
    require(facts[-1][0]==K and all(0<r<Y and 0<u<Y and r*u%Y==1 for _,r,u in facts),'units')
    for name,total in [('square446',1445642501),('square1400',3092129856)]:
        block=records(name)
        require(len(block)==71 and sum(r[2] for r in block)==15602932800,name)
        require(all((a,b)==(61*i,61*i+61) and n>t>0 and not h
                    for i,(a,b,n,x,t,h) in enumerate(block)) and sum(r[4] for r in block)==total,name)
    for name,e,total in [('twocubes',1,932629937),('cube6500',2,1515515507)]:
        block=records(name)
        require(len(block)==127 and sum(r[3] for r in block)==9792921600,name)
        require(all((k,a,b)==(e,139*i,139*i+139) and n>t>0 and not h
                    for i,(k,a,b,n,t,h) in enumerate(block)) and sum(r[4] for r in block)==total,name)
    for name,total in [('cubetail143_prefix',13786477755),('fourcube143_prefix',9945741357)]:
        block=records(name)
        require(len(block)==17653 and sum(r[1] for r in block)==76277956608,name)
        require(all(i==j and n>t>0 and not h for i,(j,n,t,h) in enumerate(block))
                and sum(r[2] for r in block)==total,name)


def generate(room,word=()):
    if any(e%2 for e in word) and any(e%3 for e in word):
        yield word
    for e in range(2,room+1):
        if e%2==0 or e%3==0:
            yield from generate(room-e,word+(e,))


def tests(w):
    for j,(d,r,h) in enumerate(RULES):
        indices=[i for i,e in enumerate(w) if e%d]
        if len(indices)!=1 or w[indices[0]]%d!=r:
            continue
        i=indices[0]
        t=sum(w[i:])
        threshold=CUTS.get(sum(w),(0,0,0))[j]
        if threshold and t>=threshold:
            require(K**sum(w[:i])*(h*U)**t>=Y,'tail')
            yield i+1,d,r,h,t


def derive():
    require(S==D*Y and Y%8==3 and Y%31==17 and pow(Y,10,31)==25,'fixed input')
    require(K**14<Y<K**15 and all(h*U>K for d,r,h in RULES),'weight')
    for n in range(1,15):
        cuts=tuple(next((t for t in range(1,n+1) if K**(n-t)*(h*U)**t>=Y),0)
                   for d,r,h in RULES)
        require(cuts==CUTS.get(n,(0,0,0)),('cutoffs',n))
    allwords=set(generate(14))
    live=set()
    hist=Counter()
    table=['prime_order,position,modulus,residue,bound_in_1e18,suffix_weight']
    for w in sorted(allwords,key=lambda x:(sum(x),x)):
        reasons=list(tests(w))
        if not reasons:
            live.add(w)
            continue
        hist[tuple(t[1:3] for t in reasons)]+=1
        table.append(' '.join(map(str,w))+','+','.join(map(str,reasons[0])))
    labels=lambda ws:{tuple(sorted(w)) for w in ws}
    require((len(labels(allwords)),len(allwords),len(labels(live)),len(live))==(35,245,24,152),'counts')
    require(hist=={((2,1),):47,((3,2),):31,((3,1),):8,((2,1),(3,1)):7},'overlap')
    for k,names,count in [(1,14,55),(2,8,84),(3,2,13)]:
        part={w for w in live if sum(e%2 for e in w)==k}
        require(len(labels(part))==names and len(part)==count,('odd primes',k))
        require(all(all(e==3 or e%2==0 for e in w) for w in part),'odd exponents')
        require(all(max(e for e in w if e%2==0)<={1:8,2:4,3:2}[k] for w in part),'even exponents')
    return live,table


def compare(live):
    original=[tuple(map(int,r['exponents'].split())) for r in
              DictReader((ROOT/'min14_cube6500_lists.csv').read_text().splitlines())]
    require(len(set(original))==len(original)==50 and sum(sum(w)>14 for w in original)==18,'original')
    pool={tuple(sorted(w)) for w in generate(14)}
    require(pool-set(original)=={(4,9),(3,3,8),(3,10)},'scope difference')
    labels={tuple(sorted(w)) for w in live}
    require(labels<=set(original),'canonical scope')
    current=[r for r in DictReader((ROOT/'min14_odd143_orders.csv').read_text().splitlines())
             if r['original_50']=='1']
    require(len(current)==50 and all(max(w)<=8 for w in live),'order encoding')
    require({r['exponents'] for r in current}=={''.join(map(str,w)) for w in original},'labels')
    for r in current:
        matches={''.join(map(str,w)) for w in live if ''.join(map(str,sorted(w)))==r['exponents']}
        require(sorted(matches)==r['remaining_orders'].split() and
                bool(matches)==(r['decision']=='open'),r['exponents'])


if __name__=='__main__':
    require(argv[1:] in ([],['--compare']),'optional --compare')
    inputs()
    live,table=derive()
    require(WITNESSES.read_text().splitlines()==table,'witness file')
    if argv[1:]:
        compare(live)
        print('Matched all 50 original labels and all 152 remaining orders.')
    print('35 lists / 245 orders -> 24 lists / 152 orders. 93 single inequalities.')
    print('Archive checks only. Replay the numerical inputs separately. d=143 OPEN.')
