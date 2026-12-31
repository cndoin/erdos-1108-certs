"""Check square-class controls and deliberately damage the d=143 extension."""
from pathlib import Path
from sys import argv
from tempfile import TemporaryDirectory

import min14_square4731 as m
from min14_order1400_tests import rejected
from min14_square4731 import require


def tests(paths):
    data=m.archive()
    bins=m.rows(m.BINS,m.IHEAD)
    require(len(paths) in (0,4),'supply the first four blocks in both widths')
    if paths:
        a,b=m.control(paths[:2],paths[2:])
        require(a==data[:4],'first blocks')
        if len(data)==4:
            require(b==bins,'control bins')
    for bad in (data[1:],data+data[-1:],data[:-1],[data[0][:-1]+(1,)]+data[1:]):
        rejected(lambda:m.validate(bad,bins))
    for bad in (bins[1:],bins[::-1],bins+bins[-1:],[(1401,0)]+bins[1:]):
        rejected(lambda:m.validate(data,bad))
    rejected(lambda:m.validate(m.rows(m.old.BLOCKS,m.BHEAD),bins))
    rejected(lambda:m.parts([m.BLOCKS,m.BINS]))
    with TemporaryDirectory() as tmp:
        raw=Path(tmp)/'raw'
        blocks=Path(tmp)/'blocks'
        full=[(i,0) for i in range(1,m.START+1)]+bins
        raw.write_bytes(m.text(m.IHEAD,full).encode('ascii'))
        require(m.archive([m.BLOCKS,raw])==data,'expanded bins')
        blocks.write_bytes(m.BLOCKS.read_bytes().rstrip())
        rejected(lambda:m.parts([blocks,raw]))
        full[0]=(1,1)
        full[-1]=(m.END,full[-1][1]-1)
        raw.write_bytes(m.text(m.IHEAD,full).encode('ascii'))
        rejected(lambda:m.parts([m.BLOCKS,raw]))


if __name__=='__main__':
    tests(argv[1:])
    print('Widths matched.' if argv[1:] else 'Archive only. Supply both width controls separately.')
    print('Reordered, truncated, overlapping and damaged rows rejected.')
