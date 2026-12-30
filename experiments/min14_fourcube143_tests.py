"""Negative tests for the new cubic scan and a direct check of the exponent-two classes."""
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

import min14_fourcube143 as m
from min14_order1400_tests import rejected


def classes():
    for p in range(7,998):
        if p!=9 and (p%3!=1 or any(p%k==0 for k in range(2,isqrt(p)+1))):
            continue
        cubes={pow(i,3,p) for i in range(p) if gcd(i,p)==1}
        direct={i for i in range(1,p) if gcd(i,p)==1 and m.Y*pow(i,-2,p)%p in cubes}
        crt={m.Y**2*u%p for u in cubes}
        char={i for i in range(p) if pow(i*i,(p-1)//3,p)==pow(m.Y,(p-1)//3,p)}
        m.require(direct==crt==char and len(crt)==(p-1)//3,('local',p))


def damaged(folder):
    lines=m.ARCHIVE.read_bytes().splitlines(keepends=True)
    path=folder/'bad.csv'
    for bad in (lines[:2]+lines[3:],lines+lines[1:2],
                lines[:-1]+[lines[-1].rstrip()],lines[:-1]+[lines[-1][:-2]+b'1\n']):
        path.write_bytes(b''.join(bad))
        rejected(lambda:m.coverage([path],True))
    # A valid shorter prefix and the older exponent-one sweep cannot replace these rows.
    path.write_bytes(b''.join(lines[:-1]))
    rejected(lambda:m.verify([path],True))
    rejected(lambda:m.verify([m.ROOT/'min14_cubetail143_prefix.csv'],True))
    if len(lines)-1<m.BLOCKS:
        rejected(lambda:m.verify([],False))


if __name__=='__main__':
    classes()
    m.verify([],True)
    with TemporaryDirectory() as folder:
        damaged(Path(folder))
    print('All local images matched. Invalid and mismatched rows rejected.')
