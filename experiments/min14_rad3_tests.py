"""Controls for the scaled cube gaps. No full sweeps needed."""
from csv import DictReader
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import min14_rad3 as crt
import min14_rad3_lists as proof
from min14_rad3 import CASES, Y, require


def offsets():
    for c,d,gap in CASES:
        a,b,g,z=crt.constants(c,d,gap)
        require((2*c,g*b)==(g*a,d//(c*c)),c)
        for p in (*crt.BASE,*crt.REST):
            # Recover j by multiplication with positive powers only.
            phi=sum(gcd(i,p)==1 for i in range(p))
            vals=set()
            for i in range(1,p):
                if gcd(i,p)>1:
                    continue
                j=Y*pow(i,phi-2,p)%p
                require((i*i*j-Y)%p==0,(c,p))
                vals.add((a*i+b*j-z)%p)
            require(vals==crt.local(p,a,b,z),(c,p))
            if p in crt.REST and p<=97:
                masks=crt.masks(p,vals,193)
                for u,m in enumerate(masks):
                    require(all((m>>k)&1==int((u+k*crt.P)%p in vals)
                                for k in range(193)),(c,p,u))
        for dx in [-5,0,3]:
            x=crt.root(Y)+dx
            t=Y//x**2
            r=c*x
            u=d//c**2*t
            w=a*x+b*t
            require((g*w)**3-27*r*r*u==(r-u)**2*(8*r+u),c)
    require(set(crt.BASE+tuple(crt.REST))=={9,32}|{
        p for p in range(5,600) if all(p%i for i in range(2,p))},'moduli')
    base=(8,9,5,7)
    allow={q:{0,1,q-1} for q in base}
    period=prod(base)
    with patch.object(crt,'BASE',base):
        reps=list(crt.representatives(allow))
    require(len(set(reps))==len(reps)==3**len(base),'toy CRT')
    for top in [1,period-1,period,period+1,64*period-1,64*period+1]:
        n,k=divmod(top,period)
        got=sorted(r+j*period for r in reps for j in range(n+(r<=k)))
        expected=[h for h in range(1,top+1) if all(h%p in allow[p] for p in base)]
        require(got==expected and period in reps,top)


def narrow():
    rows=list(DictReader(proof.FIFTH.read_text().splitlines()))
    for c,d,_ in CASES:
        a,b=proof.parameters(c,d)
        G=proof.CLOSE[c]
        M=d*Y
        hi,cap,floor=proof.LIMITS[c]
        def left(r,q):
            return (a*(M-G))**2*r**9*q**3
        for q,t in [(proof.K,cap),(proof.K**2,hi)]:
            require(left(t,q)<=Y*(b*M)**2<left(t+1,q),c)
        require(floor*b*M*proof.K**2<a*(M-G)*(hi+1)**2,c)
        # Retain the original variables P,r rather than clearing beta.
        allowed={}
        for p in (2,5,7,9,13):
            units=[t for t in range(1,p) if gcd(t,p)==1]
            allowed[p]={(a*r*r-b*v)%p for r in units for v in units for q in units
                        if (v*v*r**5*q**3-Y)%p==0}
        valid={t for t in range(-255,256) if 0<abs(t)*M<=a*G*hi*hi and
               all(t%p in s for p,s in allowed.items())}
        part=[row for row in rows if int(row['c'])==c]
        require({int(row['delta']) for row in part}==valid,c)
        for row in part:
            r=int(row['lower_exclusive'])
            t=abs(int(row['delta']))
            require(r==proof.K or G*a*r*r<M*t,row)
            require(G*a*(r+1)**2>=M*t and int(row['upper_inclusive'])==hi,row)


def negative():
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/'partial.csv'
        path.write_bytes(proof.FIFTH.read_bytes()[:-3])
        original=[proof.RAD,proof.RAD,proof.FIFTH,proof.FIFTH]
        for i in range(4):
            changed=original.copy()
            changed[i]=path
            try:
                proof.check_inputs(changed)
            except ValueError as exc:
                require(exc.args[0]==('replay mismatch',path),exc)
            else:
                raise ValueError('accepted altered replay')


if __name__=='__main__':
    offsets()
    narrow()
    negative()
    print('Local conditions, offsets, CRT endpoints, narrow bounds and damaged replays checked.')
