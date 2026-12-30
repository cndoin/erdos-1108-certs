"""Instantiate the archived d=143 cubic sweep for Y = x^2 y^3 in a fresh directory."""
from hashlib import sha256
from pathlib import Path
from sys import argv

ROOT=Path(__file__).resolve().parent


def source(name,expected):
    data=(ROOT/name).read_bytes()
    if sha256(data).hexdigest()!=expected:
        raise ValueError(name)
    return data.decode('ascii')


def change(s,a,b):
    if s.count(a)!=1:
        raise ValueError(a)
    return s.replace(a,b)


def build(out):
    base=source('min14_twocubes.cpp','2b9e1b71745cb3a026a9e4c3d42884e2dc0e7adee6e82511b5ceec10142a00f0')
    run=source('min14_cubetail143.cpp','5ec34b0addb828687b063dab570ab0941f5b44f0d191994dbc89b16b66e59590')
    test=source('min14_cubetail143_test.cpp','93451c276a33120d2f5904d9c00d9902b381f4b52859330116bcb744e907abaa')
    run=change(run,'Y = z u^3','Y = z^2 u^3')
    run=change(run,'Test test{1};','Test test{2};')
    run=change(run,'lower=4000*cube143::unit,upper=182126*cube143::unit',
                   'lower=6500*cube143::unit,upper=135000*cube143::unit')
    # Independently compare x^2 and Y after raising to the cubic character exponent.
    test=change(test,'return r==s && s!=0;', 'return r*r%p==s && s!=0;')
    out.mkdir()
    for name,s in [('min14_twocubes.cpp',base),('min14_cubetail143.cpp',run),
                   ('min14_cubetail143_test.cpp',test)]:
        (out/name).write_bytes(s.encode('ascii'))


if __name__=='__main__':
    build(Path(argv[1]))
