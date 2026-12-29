"""Fixed d=143. Verify the progression output and reconstruct exact factorials."""
from csv import reader
from hashlib import sha256
from io import StringIO
from math import factorial, gcd
from pathlib import Path
from sys import argv

from min14_factorial143 import BLOCK as H, ROOT, SMALL, verify_rows
from min14_long143 import ARCHIVE, prefix, validate
from min14_order1400 import Y, require

HEADER='start,residue,count,product_mod_Y,inverse_mod_Y'
FHEAD='K,factorial_mod_Y,inverse_mod_Y'
W=2**40
PLAN=((64,2,1),(66,6,1),(72,8,1),(64,5,5),(69,3,5),(72,8,5))
PROGRESS=ROOT/'min14_six143.csv'
FACTS=ROOT/'min14_six143_factorials.csv'
UNITS=ROOT/'min14_six143_units.csv'
UHEAD='K,product_mod_Y,inverse_mod_Y'


def numbers(data,header):
    head,*rows=reader(StringIO(data.decode('ascii')))
    require(data.endswith(b'\n') and head==header.split(','),'header or truncation')
    return [tuple(map(int,row)) for row in rows]


def original(replay=None):
    require(Y*959920164403200==sum(map(factorial,(14,17,24,143))),'Y')
    require(validate(replay=replay)==27 and H==2**44,'27H')
    raw=ARCHIVE.read_bytes()
    require(sha256(prefix(raw,20)).hexdigest()=='ae1793da9a9583c41acd3f1543543b2ef63149e30a8239bdfeaa7ac74e793bbf','20H')
    return {k//H:r for k,r,u in numbers(raw,FHEAD) if k>=H}


def part(rows,t,length,s,*,small=False,partial=False):
    keys=((2**16,) if small else (2**16,2**24,2**32))
    keys+=tuple(j*(2**18 if small else W) for j in range(1,length+1))
    if partial:
        keys=keys[:len(rows)]
    require((t,length,s) in PLAN,'parameters')
    require([r[:3] for r in rows]==[(t,s,k) for k in keys],('keys',t,s))
    v=1
    n=0
    out={}
    for a,b,k,r,u in rows:
        require(0<r<Y and 0<u<Y and r*u%Y==1 and gcd(r,Y)==1,('inverse',t,s,k))
        if small or k==2**16:
            for j in range(n,k):
                v=v*(6*(t*W+j)+s)%Y
            require(v==r,('direct',t,s,k))
            n=k
        out[k]=r
    return out


def records(f):
    return numbers(Path(f).read_bytes(),HEADER)


def residue(data,f):
    # Only the interval (24H,30H] needs a new calculation.
    rows=numbers(data,HEADER)
    require(len(rows)==50 and H==16*W,'sizes')
    it=iter(rows)
    value=f[24]
    for s in (1,5):
        lo=64
        for t,length,u in PLAN:
            if s!=u:
                continue
            require(t==lo,'tiling')
            seg=part([next(it) for _ in range(3+length)],t,length,s)
            value=value*seg[W*length]%Y
            lo+=length
        require(lo==80,'tile end')
    value=value*pow(12,H,Y)*f[15]*f[10]*f[4]*pow(f[12]*f[8]*f[5],-1,Y)%Y
    require(0<value<Y and gcd(value,Y)==1,'30H unit')
    return value


def replay(folder):
    result=(HEADER+'\n').encode()
    for t,length,s in PLAN:
        data=(folder/f'x{t}.{s}').read_bytes()
        rows=numbers(data,HEADER)
        part(rows,t,length,s)
        result+=data.split(b'\n',1)[1]
        p=folder/f'test{t}.{s}'
        small=part(records(p),t,length,s,small=True)
        require(small[2**16]==rows[0][3],'test overlap')
    return result


def certificate(data,old):
    z=residue(data,old)
    return ARCHIVE.read_bytes()+f'{30*H},{z},{pow(z,-1,Y)}\n'.encode()


def frontiers(rows,f):
    """Multiply only the terms prime to 6 after (27H)!."""
    require(6*72*W==27*H and 6*80*W==30*H,'frontier indices')
    chunks={}
    for t,s,n,r,u in rows:
        if t==72 and n>=W:
            require((s,n) not in chunks and r*u%Y==1,'frontier input')
            chunks[s,n]=(r,u)
    yield UHEAD
    for i in range(1,9):
        n=i*W
        if (1,n) not in chunks or (5,n) not in chunks:
            return
        p,v=chunks[1,n]
        q,w=chunks[5,n]
        z=f[27]*p*q%Y
        inverse=pow(f[27],-1,Y)*v*w%Y
        require(z*inverse%Y==1 and gcd(z,Y)==1,'frontier unit')
        yield f'{27*H+6*n},{z},{inverse}'


def check(long_path=None,folder=None):
    f=original(long_path)
    data=PROGRESS.read_bytes()
    require(sha256(data).hexdigest()=='bc4353d239b9c9358814ddbab45deda98239e1e632bc3358d1af5aaf7ee07b0b',
            'progression archive digest')
    require(sha256(FACTS.read_bytes()).hexdigest()=='362b742410417dcaf1d87c1b00ed4ff91555ab05f3d0f1b9772ad1809140e51e',
            'factorial archive digest')
    if folder is not None:
        require(data==replay(folder),'raw six-step run')
    require(FACTS.read_bytes()==certificate(data,f),'exact factorial prefix and new value')
    units=list(frontiers(numbers(data,HEADER),f))
    require(len(units)==9 and UNITS.read_text().splitlines()==units,'eight unit products')
    keys=SMALL+tuple(i*H for i in range(1,28))+(30*H,)
    require(verify_rows(FACTS,keys)==30*H,'factorial record')


if __name__=='__main__':
    require(len(argv) in (1,3),'optional raw long replay and progression folder')
    check(*map(Path,argv[1:]))
    print('30H factorial and legacy controls matched.' if len(argv)==3
          else 'Archive only. Run the C++ replays separately.')
