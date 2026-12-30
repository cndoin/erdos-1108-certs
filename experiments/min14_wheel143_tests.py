"""Corruption tests and independent order comparisons for the 72H archive."""
from sys import argv
from tempfile import TemporaryDirectory
from pathlib import Path

import min14_wheel143 as wheel
from min14_order1400_tests import rejected
from min14_six143_orders import bounds
from min14_wheel143_orders import BOXES, H, K, bands, enumerate_orders, require


def corruptions():
    data=wheel.PROG.read_bytes()
    lines=data.splitlines(keepends=True)
    for bad in [lines[:-1],lines+[lines[-1]],lines[:5]+lines[6:],lines[:2]+lines[1:]]:
        rejected(lambda:wheel.reconstruct(b''.join(bad),wheel.JOBS))
    for pos in range(6):
        row=lines[-1].decode().strip().split(',')
        row[pos]=str(int(row[pos])+1)
        bad=b''.join(lines[:-1])+(','.join(row)+'\n').encode()
        rejected(lambda:wheel.reconstruct(bad,wheel.JOBS))
    # Replace a whole residue / inverse pair by another valid unit.
    # The digest must still reject this. Unit tests alone cannot tell.
    with TemporaryDirectory() as tmp:
        for name in ('PROG','FACTS','UNITS'):
            original=getattr(wheel,name)
            path=Path(tmp)/original.name
            rows=original.read_bytes().splitlines(keepends=True)
            rows[-1]=rows[-1].rsplit(b',',2)[0]+b',1,1\n'
            path.write_bytes(b''.join(rows))
            require(path.read_bytes()!=original.read_bytes(),'mutation')
            try:
                setattr(wheel,name,path)
                rejected(wheel.check)
            finally:
                setattr(wheel,name,original)


def comparisons():
    # The earlier proof uses individual exponents or cumulative suffixes.
    # Even with its weaker cubic floor it gives the same decisions here.
    for k in (30*H,K):
        for s in enumerate_orders():
            checks={j:list(bounds(s,j,k)) for j in (3,4)}
            expected=[not any(p>q*hi**b if lower else p<q*lo**b
                              for lower,p,q,b in checks[j]) for j,lo,hi in BOXES]
            require(list(bands(tuple(map(int,s)),k))==expected,(s,k))


if __name__=='__main__':
    require(len(argv)==1 and wheel.check()==K,'archive')
    corruptions()
    comparisons()
    print('Rejected corrupted records. Both comparisons agree on all 3360 band decisions.')
