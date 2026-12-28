"""Independent 20H enumeration plus archive rejection tests. Run with -S -O."""
from csv import DictReader
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
from min14_frontier143 import ROOT, R, UNIT, frontier, scans, validate, require
from min14_live143 import arithmetic, power_rows
from min14_long143 import ARCHIVE, prefix

arithmetic()
power_rows(ROOT/"min14_joint.csv", {(5,4):UNIT//10}, historical=True)
power_rows(ROOT/"min14_extra143.csv", {(3,1):UNIT,(5,3):UNIT,(7,6):UNIT}, historical=True)
power_rows(ROOT/"min14_mixed143.csv", {(3,2):5*UNIT}, historical=True)
k = 20 * (1 << 44)
require(k**15 < R < k**16, 'weight')
raw = {es for n in range(2,8) for es in combinations_with_replacement(range(2,14),n)
       if sum(es)<=15 and gcd(*es)==1}
square = {es for es in raw if sum(e%2 for e in es)!=1 or
          k**sum(e for e in es if e%2==0)*(24*UNIT)**sum(e for e in es if e%2)<R}
# For each leftover exception, (exponent, q, lower bound) for one prime.
extra = {(3,10): [(10,3,UNIT)], (3,3,8): [(8,3,2*UNIT)],
         (3,11): [(11,3,2*UNIT)], (5,8): [(8,5,UNIT)],
         (6,7): [(6,7,UNIT)], (5,9): [(5,3,2*UNIT),(9,5,UNIT//10)]}
for es,tests in extra.items():
    floor = k**sum(es)
    if sum(e%2 for e in es)==1:
        odd = next(e for e in es if e%2)
        floor = floor//k**odd*(24*UNIT)**odd
    for e,q,h in tests:
        require([a for a in es if a%q]==[e], es)
        require((q,e%q,h) in {(3,1,UNIT),(3,2,2*UNIT),(5,3,UNIT),
                               (5,4,UNIT//10),(7,6,UNIT)}, 'local test')
        floor = floor//k**e*h**e
    require(floor>=R, es)
require(len(raw)==108 and len(square)==80 and set(extra)<square, 'direct counts')
opened = square-set(extra)
ab = {es for es in square if any(e%2==0 for e in es) and all(e%2==0 or e in (3,9) for e in es)}
require(len(ab)==35 and ab-opened=={(3,10),(3,3,8)}, 'square-cube exceptions')
rows = list(frontier())
require(opened == {es for es,_,t in rows if t=='open'}, 'all')
require(opened & ab == {es for es,g,t in rows if g==(2,3) and t=='open'}, 'family')
with (ROOT/'min14_frontier143.csv').open() as f:
    require([(tuple(map(int,r['exponents'].split())),tuple(map(int,r['outer_exponents'].split())),
              r['first_decisive_test']) for r in DictReader(f)]==rows, 'table')


def reject(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('unexpected acceptance')


with TemporaryDirectory() as tmp:
    file = Path(tmp)/'test.csv'
    data = ARCHIVE.read_bytes()
    file.write_bytes(prefix(data,20))
    reject(validate,file)
    reject(validate,ARCHIVE,file)
    file.write_bytes(prefix(data,26))
    reject(validate,file)
    file.write_bytes(data.rsplit(b',',1)[0]+b',1\n')
    reject(validate,file)
    lines = data.splitlines(keepends=True)
    # A valid unit/inverse pair is not necessarily the specified factorial.
    lines[30] = lines[30].split(b',')[0]+b',1,1\n'
    file.write_bytes(b''.join(lines))
    reject(validate,file)
    reject(validate,ARCHIVE,file)
    scans_data = (ROOT/'min14_tail143.csv').read_bytes()
    file.write_bytes(scans_data.rstrip()[:-1]+b'1\n')
    reject(scans,file,21,24)
    file.write_bytes(b''.join(scans_data.splitlines(keepends=True)[:-1]))
    reject(scans,file,21,24)
print('Independent 20H enumeration and rejection tests passed')
