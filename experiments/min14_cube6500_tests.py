"""Damaged archives and an independent derivation of the square-cube gap."""
from collections import Counter
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

from min14_cube6500 import K, L, ROOT, SCAN, TABLE, U, X, Y, Z, check_scan, require
from min14_radical143 import FILES, check_scans


def mutations():
    with TemporaryDirectory() as folder:
        files=[SCAN]+[ROOT/f for f in FILES]
        copies=[Path(folder)/f.name for f in files]
        for src,dst in zip(files,copies):
            dst.write_bytes(src.read_bytes())
        check_scan(copies[0])
        check_scans(*copies[1:])
        for i,path in enumerate(copies):
            source=path.read_text()
            lines=source.splitlines(keepends=True)
            bad=[''.join(lines[:-1]),''.join([lines[0],lines[2],*lines[2:]])]
            for j in range(len(lines[-1].split(','))):
                fields=lines[-1].strip().split(',')
                fields[j]=str(int(fields[j])+1)
                bad.append(''.join(lines[:-1])+','.join(fields)+'\n')
            for case,content in enumerate(bad):
                path.write_text(content)
                try:
                    if i:
                        check_scans(*copies[1:])
                    else:
                        check_scan(path)
                except ValueError:
                    pass
                else:
                    raise RuntimeError(('accepted modified archive',path,case))
            path.write_text(source)


def independent():
    # Generate the multiplicities in the two coprime bases separately.
    def parts(budget,largest,odd=False):
        for i in range(min(budget,largest),0,-1):
            if odd and i%2==0:
                continue
            yield (i,)
            for tail in parts(budget-i,i,odd):
                yield tail+(i,)
    require(K**16>Y and L**3*K**12>Y,'total and lone cube weights')
    require(L**9*X**2>Y and Z**8*L**3>4**6*Y and Z**8*K**6>Y,'eighth and ninth')
    d=4000*U
    require(d**10*L**3>Y and d**4*K**6*L**3>Y,'mode 1')
    derived={}
    for b in parts(4,4,True):
        for a in parts((15-3*sum(b))//2,7):
            es=tuple(sorted([2*i for i in a]+[3*j for j in b]))
            if gcd(*es)>1 or b==(3,) or (b==(1,) and sum(a)>=6):
                continue
            if a in [(4,),(5,),(2,3)]:
                continue
            if b==(1,3):
                require(a==(1,) and K**18>6141761902043643**2*Y,'high odd')
                label='above_6141761902043643'
            elif 4 in a:
                require(a==(1,4) and b==(1,) and K**12*L**3>539**2*Y,'high even')
                label='above_539'
            elif 1 not in a:
                require(set(a)=={2},'equality')
                label='equal'
            else:
                require(max(a)<=3 and a.count(3)<=1,'small ratio')
                label='below_1/4'
            require(es not in derived,'duplicate exponents')
            derived[es]=label
    from csv import DictReader
    with TABLE.open() as f:
        rows=list(DictReader(f))
    require(Counter(r['decision'] for r in rows)==
            {'weight':7,'square':10,'cube2':1,'cube1':1,'ninth':1,'open':30},'historical labels')
    require(derived=={tuple(map(int,r['exponents'].split())):r['a_over_C_squared']
                      for r in rows if r['decision']=='open'},'independent gap')


if __name__=='__main__':
    mutations()
    independent()
    print('Modified scans rejected and independent base enumeration matched')
