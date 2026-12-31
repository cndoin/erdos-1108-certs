"""Instantiate the d=143 quadratic sieve for (1400, 4731] in units of 10^18."""
from pathlib import Path
from sys import argv

from min14_fourcube143_build import change, source


def build(out,words=224):
    run=source('min14_square446.cpp','1dc4d796c9fd89ad27af2305c38bee40dd27c8d674a6ef8e0050be87a33f147b')
    test=source('min14_square446_test.cpp','3f54fd510bd52bdb6d5ac1eaba7e29f86520d79e7c66ca6238c5874692ee887f')
    run=change(run,'through 1400 units when compiled with -DSQUARE1400.',
                   'from 1400 through 4731 units (selected here).')
    run=change(run,'#ifdef SQUARE1400','#if 1')
    run=change(run,'start=446,end=1400,words=64',f'start=1400,end=4731,words={words}')
    out.mkdir()
    (out/'min14_square446.cpp').write_bytes(run.encode('ascii'))
    (out/'min14_square446_test.cpp').write_bytes(test.encode('ascii'))


if __name__=='__main__':
    build(Path(argv[1]))
