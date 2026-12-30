"""Check the fixed lift gap via direct pairs, boundary offsets and all 307 orders."""
from csv import DictReader
from math import comb, gcd
from min14_liftgap143 import (BASE,TAIL,P,R,LIFTS,Y,S,require,
                              parameters,local,reps,mask,radical)
import min14_weight143 as m


def controls(c,d):
    g,z,n=parameters(c,d)
    good={}
    for p in BASE+TAIL:
        cubes={}
        for j in range(p):
            cubes.setdefault(pow(j,3,p),[]).append(j)
        direct=set()
        for i in range(p):
            if gcd(i,p)==1:
                for j in cubes.get(Y*pow(i,-2,p)%p,[]):
                    direct.add((2*c//g*i+3*d//g*j-z)%p)
        good[p]=local(c,d,g,z,p)
        require(direct==good[p],('local',p))
    rows=reps(good)
    require(len(set(rows))==len(rows) and 0<min(rows)<=max(rows)<=P,'CRT range')
    require(all(all(r%p in good[p] for p in BASE) for r in rows),'CRT entries')
    size=n//P+1
    for p in TAIL:
        if p>139:
            break
        masks=mask(p,good[p],size)
        for r,word in enumerate(masks):
            for j in (0,1,p-1,p,63,64,size-2,size-1):
                require(bool((word>>j)&1)==((r+j*P)%p in good[p]),('mask',p,r,j))
    for r in [1,n%P,n%P+1,P]:
        end=r+P*(n//P+(r<=n%P)-1)
        require(0<end<=n<end+P,'last row')
    coeff=[sum(comb(2,i)*3**i*comb(3,k-i)*(-2)**(k-i)
               for i in range(3) if 0<=k-i<=3) for k in range(6)]
    require(coeff==[1,0,-15,10,60,-72],'difference polynomial')
    v=g*(z+n)
    require(sum(abs(coeff[k])*R**k*v**(5-k) for k in range(2,6))<v**5-3125*S,'endpoint')


def ordered():
    m.check()
    words=[s for row in DictReader(m.ORDERS.read_text().splitlines())
           for s in row['remaining_orders'].split()]
    require(len(words)==307,'global set')
    for (c,d,_),expected in zip(LIFTS,radical(),strict=True):
        kept=set()
        for word in words:
            es=tuple(map(int,word))
            low=high=False
            for p,q,e in m.old.vertices(es,m.old.floors(es,m.K)):
                lhs=(10*c)**e*p**5
                rhs=(d*Y**2)**e*q**5
                low|=lhs<=11**e*rhs
                high|=lhs>=9**e*rhs
            if low and high:
                kept.add(word)
        require(kept==expected,('vertices',c))


if __name__=='__main__':
    for c,d,_ in LIFTS:
        controls(c,d)
    ordered()
    print('Both local images, mask endpoints and all 307 ordered comparisons passed.')
