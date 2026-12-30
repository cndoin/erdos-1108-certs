"""Fixed d=143. Check progression output and reconstruct factorials and unit bounds."""
from hashlib import sha256
from math import factorial, gcd, prod
from pathlib import Path
from sys import argv

import min14_six143 as old
from min14_six143 import ROOT, Y, H, require, numbers, verify_rows, SMALL

HEAD='stride,residue,start,count,product_mod_Y,inverse_mod_Y'
PROG=ROOT/'min14_wheel143.csv'
FACTS=ROOT/'min14_wheel143_factorials.csv'
UNITS=ROOT/'min14_wheel143_units.csv'
# Each job covers a <= index/H < b in the progression m*index+r.
JOBS=((6,1,5,12),(6,5,5,12))
SEAL='a2bf09af2b4bf01d8d8e9fe33adce2e17116d1bb5abc15e9867fdaf23e3bf372'
FACTORIAL_KEYS=tuple(range(1,28))+(30,36,42,48,54,60,72)


def keys(a,b,small):
    w=2**18 if small else H
    return ([2**16] if small else [2**16,2**24,2**32,2**40,2**42])+[i*w for i in range(1,b-a+1)]


def part(job,rows,small=False):
    m,r,a,b=job
    require((m==6 and r in (1,5) and 5<=a<b<=32) or
            (m==2 and r==1 and (a,b) in ((15,16),(30,32))),'job')
    require([row[:4] for row in rows]==[(m,r,a,k) for k in keys(a,b,small)],('coverage',job))
    last=0
    direct=1
    w=2**18 if small else H
    out={}
    for _,_,_,k,z,u in rows:
        require(0<z<Y and 0<u<Y and gcd(z,Y)==1 and z*u%Y==1 and pow(z,-1,Y)==u,('unit',job,k))
        if small or k==2**16:
            for j in range(last,k):
                direct=direct*(m*(a*w+j)+r)%Y
            require(direct==z,('direct',job,k))
            last=k
        out[k]=(z,u)
    return out


def replay(folder,jobs):
    raw=(HEAD+'\n').encode()
    for job in jobs:
        suffix='.'.join(map(str,job))
        for small in (True,False):
            data=(folder/(('small.' if small else 'x.')+suffix)).read_bytes()
            part(job,numbers(data,HEAD),small)
            if not small:
                raw+=data.split(b'\n',1)[1]
    return raw


def pair(z):
    z%=Y
    u=pow(z,-1,Y)
    require(z*u%Y==1 and gcd(z,Y)==1,'new unit')
    return z,u


def encode(k,p):
    return f'{k},{p[0]},{p[1]}\n'.encode()


def reconstruct(raw,jobs):
    require(H==2**44 and sum(map(factorial,[14,17,24,143]))==959920164403200*Y,'fixed sum')
    facts=old.FACTS.read_bytes()
    f={k//H:(z,u) for k,z,u in numbers(facts,old.FHEAD) if k>=H}
    require(sorted(f)==list(range(1,28))+[30],'old factorial keys')
    rows=numbers(raw,HEAD)
    index=0
    unit=(old.UHEAD+'\n').encode()
    # The two residues may be supplied in either order, with identical cuts.
    by_job={}
    for job in jobs:
        m,r,a,b=job
        length=len(keys(a,b,False))
        require(job not in by_job,'duplicate job')
        by_job[job]=part(job,rows[index:index+length])
        index+=length
    require(index==len(rows),'additional input')
    odd={}
    for (m,r,a,b),d in by_job.items():
        if m==2:
            odd[b]=(a,d[(b-a)*H])
    ranges=sorted((a,b) for m,r,a,b in by_job if m==6 and r==1)
    require(ranges==sorted((a,b) for m,r,a,b in by_job if m==6 and r==5),'matched cuts')
    end=5
    seed=f[30]
    fronts={5:seed}
    for a,b in ranges:
        require(a==end,'noncontiguous progressions')
        left=by_job[6,1,a,b]
        right=by_job[6,5,a,b]
        for k in left:
            p=pair(seed[0]*left[k][0]*right[k][0])
            require(p[1]==seed[1]*left[k][1]*right[k][1]%Y,'reverse product')
            unit+=encode(6*(a*H+k),p)
            if k%H==0:
                fronts[a+k//H]=p
        end=b
        seed=fronts[b]
    require(end>5,'empty extension')
    for j in range(31,6*end+1):
        if j%2==0 and j//2 in odd:
            a,(z,u)=odd[j//2]
            val=pair(f[2*a][0]*z*pow(2,(j//2-a)*H,Y)*f[j//2][0]*f[a][1])
        elif j%6==0 and all(k in f for k in (j//2,j//3,j//6)):
            k=j//6
            # The unit front already includes F_30.
            val=pair(fronts[k][0]*pow(12,(k-5)*H,Y)*
                     f[3*k][0]*f[2*k][0]*f[5][0]*f[15][1]*f[10][1]*f[k][1])
        else:
            continue
        f[j]=val
        facts+=encode(j*H,val)
    return facts,unit


def check(paths=()):
    require(len(paths) in (0,3),'optional long.csv, old six-step folder and new progression folder')
    old.check(*map(Path,paths[:2]))
    raw=PROG.read_bytes()
    require(sha256(raw).hexdigest()==SEAL,'progression digest')
    if paths:
        require(replay(Path(paths[2]),JOBS)==raw,'raw progression replay')
    facts,unit=reconstruct(raw,JOBS)
    require(FACTS.read_bytes()==facts and UNITS.read_bytes()==unit,'reconstruction')
    expected=SMALL+tuple(i*H for i in FACTORIAL_KEYS)
    require(verify_rows(FACTS,expected)==expected[-1],'factorials')
    return expected[-1]


if __name__=='__main__':
    result=check(argv[1:])
    print('Last factorial:',result,'Raw runs checked.' if argv[1:] else 'Archive only.')
