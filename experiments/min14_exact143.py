"""Exact factorials at d=143 from the 192H unit products and two odd intervals."""
from hashlib import sha256
from pathlib import Path
from sys import argv

import min14_weight143 as m
from min14_weight143 import H, ROOT, require, w

EXTRA=((2,1,15,16),(2,1,30,32))
PROG=ROOT/'min14_exact143.csv'
FACTS=ROOT/'min14_exact143_factorials.csv'
SEAL='c439ff661e0e199f06fff96ac65c31aceaf1c99f270ed9288cadff4c956bda85'


def assemble(data,extra=EXTRA):
    require(data.startswith((w.HEAD+'\n').encode()),'odd header')
    raw=m.combined(m.PROG.read_bytes())+data.split(b'\n',1)[1]
    f,u=w.reconstruct(raw,m.peak.JOBS+m.JOBS+extra)
    require(u==m.UNITS.read_bytes(),'unchanged unit archive')
    return raw,f


def check(paths=()):
    m.check(paths)
    data=PROG.read_bytes()
    require(sha256(data).hexdigest()==SEAL,'odd products')
    if paths:
        require(w.replay(Path(paths[-1]),EXTRA)==data,'raw odd products')
    raw,f=assemble(data)
    require(FACTS.read_bytes()==f,'factorial archive')
    added=(32,64,96,192)
    expected=w.SMALL+tuple(i*H for i in sorted(w.FACTORIAL_KEYS+(108,144)+added))
    require(w.verify_rows(FACTS,expected)==192*H,'factorial endpoints')
    # Insertions at 32H, 64H and 96H leave the old records in their original order.
    header,*rows=f.splitlines(keepends=True)
    def omit(indices):
        return header+b''.join(r for r in rows if int(r.split(b',')[0]) not in indices)
    require(omit({i*H for i in added})==m.peak.FACTS.read_bytes(),'144H records')
    first=b''.join(data.splitlines(keepends=True)[:1+len(w.keys(15,16,False))])
    require(assemble(first,EXTRA[:1])[1]==omit({64*H,192*H}),'first odd interval')
    return raw


if __name__=='__main__':
    check(argv[1:])
    print('Raw runs matched.' if argv[1:] else 'Archive only. Replay the C++ products separately.')
    print('Exact factorials added at 32H, 64H, 96H, 192H. d=143 OPEN.')
