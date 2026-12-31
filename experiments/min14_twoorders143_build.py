"""Disjoint cubic-class continuation at d = 143 for Y = x^2 y^3."""
from pathlib import Path
from sys import argv
from min14_fourcube143_build import build as previous, change
def build(dest):
    previous(dest)
    p=dest/'min14_cubetail143.cpp'
    p.write_bytes(change(p.read_text(),'lower=6500*cube143::unit,upper=135000*cube143::unit',
                         'lower=135000*cube143::unit,upper=178745*cube143::unit').encode('ascii'))
if __name__=='__main__':
    build(Path(argv[1]))
