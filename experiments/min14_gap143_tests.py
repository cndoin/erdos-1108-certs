"""Small controls for the weighted-sum congruences, without a full sieve."""
from min14_gap143 import BASE, GAPS, H, P, Y, allowed, masks, midpoint, representatives, require


def brute(m,n,z,q):
    xs = [pow(t,m,q) for t in range(q)]
    ys = [pow(t,n,q) for t in range(q)]
    a = Y%q
    return {(m*i+n*j-z)%q for i,x in enumerate(xs) for j,y in enumerate(ys) if x*y%q==a}


def main():
    full,extra = divmod(H,P)
    for m,n in GAPS:
        z = midpoint(m,n)
        for q in [*BASE,13,17,19,97,157,211,599]:
            good = allowed(m,n,z,q)
            require(good==brute(m,n,z,q),('local',m,n,q))
            if q in BASE:
                continue
            t = masks(q,good,full+1)
            for r in range(q):
                for j in (0,1,62,63,64,65,77,1000,full-1,full):
                    require((t[r]>>j)&1==((r+P*j)%q in good),('bit',q,r,j))

    for target in [0,1,2,63,64,65,P-1,P,P+1,H-1,H,H+1]:
        vals = list(representatives({p:{target%p} for p in BASE}))
        require(vals==[(target-1)%P+1],target)
        r, = vals
        i = (target-r)//P
        require((0<=i<full+(r<=extra))==(1<=target<=H),('padding',target))
    print('All seven local controls, mask samples and CRT boundaries passed')


if __name__=='__main__':
    main()
