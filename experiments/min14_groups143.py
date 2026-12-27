"""Canonical coprime bases for the d=143 survivor list. Standard library only."""
from csv import DictReader
from math import gcd
from min14_factorial143 import ROOT, audit, require

# Permitted prime multiplicities inside each base, not in the original Y.
ALLOWED = {2:(1,2,3,4,5), 3:(1,3), 5:(1,), 7:(1,), 11:(1,)}


def split(es):
    """Return (outer exponent, inner multiplicities) for each nonempty base."""
    require(len(es)>1 and gcd(*es)==1 and all(2<=e<=11 for e in es),es)
    groups = {}
    for e in es:
        q = next(i for i in range(2,e+1) if e%i==0)
        require(e//q in ALLOWED[q],(q,e))
        groups.setdefault(q,[]).append(e//q)
    return tuple((q,tuple(sorted(ms))) for q,ms in sorted(groups.items()))


def recover(groups):
    return tuple(sorted(q*m for q,ms in groups for m in ms))


def families():
    with (ROOT/'min14_factorial143_patterns.csv').open() as f:
        rows = [tuple(map(int,row['exponents'].split())) for row in DictReader(f)
                if row['first_decisive_test']=='open']
    require(len(rows)==len(set(rows))==106,'pattern coverage')
    require(set(rows)=={es for es,_,test in audit() if test=='open'},'source')
    out = {}
    for es in rows:
        groups = split(es)
        require(recover(groups)==es,es)
        signature = tuple(q for q,_ in groups)
        out.setdefault(signature,[]).append(dict(groups))
    # Each signature is itself one surviving list of distinct prime exponents.
    require(set(out)<=set(rows),'missing primitive list')
    return out


def main():
    data = families()
    print('outer_exponents,patterns,max_Omega_in_matching_order')
    for qs in sorted(data,key=lambda t:(len(t),t)):
        profiles = data[qs]
        maxima = [max(sum(row[q]) for row in profiles) for q in qs]
        print(' '.join(map(str,qs)),len(profiles),' '.join(map(str,maxima)),sep=',')


if __name__=='__main__':
    main()
