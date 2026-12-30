"""Negative tests and a separate BigInt reconstruction of the fixed sum."""
from collections import Counter
from csv import DictReader
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from shutil import copyfile

from min14_order1400_tests import rejected
import min14_ratio143 as r


def audit(folder):
    # Run the previous independent JS checker against the longer tables.
    for src,dest in ((r.PROG,r.w.PROG),(r.FACTS,r.w.FACTS),(r.UNITS,r.w.UNITS),
                     (r.w.old.FACTS,r.w.old.FACTS)):
        copyfile(src,folder/dest.name)
    js='min14_wheel143_audit.cjs'
    copyfile(r.ROOT/js,folder/js)
    run(['node',folder/js],check=True)


def negative(folder):
    rows=r.PROG.read_bytes().splitlines(keepends=True)
    for bad in [rows[:-1],rows+[rows[-1]],rows[:28]+rows[29:],rows[:27]+rows[26:]]:
        rejected(lambda:r.w.reconstruct(b''.join(bad),r.JOBS))
    for col in range(6):
        row=rows[-1].decode().strip().split(',')
        row[col]=str(int(row[col])+1)
        bad=b''.join(rows[:-1])+(','.join(row)+'\n').encode()
        rejected(lambda:r.w.reconstruct(bad,r.JOBS))
    for name in ('PROG','FACTS','UNITS'):
        src=getattr(r,name)
        path=folder/src.name
        lines=src.read_bytes().splitlines(keepends=True)
        lines[-1]=lines[-1].rsplit(b',',2)[0]+b',1,1\n'
        path.write_bytes(b''.join(lines))
        r.require(src.read_bytes()!=path.read_bytes(),'new unit substituted')
        try:
            setattr(r,name,path)
            rejected(r.records)
        finally:
            setattr(r,name,src)


def identities(wd):
    t=tuple(map(int,wd))
    choices=[[(i,j) for i in range(e//2+1) for j in range(e//3+1) if 2*i+3*j==e] for e in t]
    for ab in product(*choices):
        for e,(a,b) in zip(t,ab):
            r.require(2*a+3*b==e,wd)
            r.require(3-e==a-3*(a+b-1),wd)
            r.require(3*(a-b)==5*(3-e)+15*(a+b-1)-e,wd)
            r.require(8*(a-b)==20*(1-b)-e-5*(4-e),wd)
        yield ab
def independent(src):
    num=Counter()
    for row in DictReader(src):
        for s in row['remaining_orders'].split():
            for ab in identities(s):
                num['all']+=1
                if s in row['T3_half'].split():
                    num['third']+=1
                    r.require(sum(i+j for i,j in ab)==len(s)+1 and max(j for i,j in ab)==1,s)
                if s in row['T4_half'].split():
                    if max(j for i,j in ab)>1:
                        r.require(s=='823',s)
                        for i,(a,b) in enumerate(ab):
                            e=int(s[i])
                            r.require(12*(a-b)==5*(4-e)+e-20*(e==3),s)
                        num['repeat']+=1
                    elif all(j==1 for i,j in ab):num['full']+=1
                    else:num['proper']+=1
    return num


if __name__=='__main__':
    r.records()
    counts=independent(r.ORDERS.read_text().splitlines())
    r.require(counts=={'all':437,'third':42,'proper':10,'full':1,'repeat':1},'monomial identities')
    with TemporaryDirectory() as tmp:
        audit(Path(tmp))
        negative(Path(tmp))
    print('Incomplete outputs and corruptions rejected.')
