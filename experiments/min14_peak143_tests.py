"""Independent checks of the d=143 records, exponent allocations and support."""
from collections import Counter
from csv import DictReader
from math import factorial
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

import min14_peak143 as m
from min14_order1400_tests import rejected
from min14_ratio143_tests import identities


def audit(folder):
    for src,dest in ((m.PROG,m.w.PROG),(m.FACTS,m.w.FACTS),(m.UNITS,m.w.UNITS),
                     (m.w.old.FACTS,m.w.old.FACTS)):
        copyfile(src,folder/dest.name)
    js='min14_wheel143_audit.cjs'
    copyfile(m.ROOT/js,folder/js)
    run(['node',folder/js],check=True)


def corrupt(folder):
    rows=m.PROG.read_bytes().splitlines(keepends=True)
    for bad in [rows[:-1],rows+[rows[-1]],rows[:52]+rows[53:],rows[:51]+rows[50:]]:
        rejected(lambda:m.w.reconstruct(b''.join(bad),m.JOBS))
    for j in range(6):
        row=rows[-1].decode().strip().split(',')
        row[j]=str(int(row[j])+1)
        bad=b''.join(rows[:-1])+(','.join(row)+'\n').encode()
        rejected(lambda:m.w.reconstruct(bad,m.JOBS))
    for name in ('PROG','FACTS','UNITS'):
        src=getattr(m,name)
        path=folder/src.name
        lines=src.read_bytes().splitlines(keepends=True)
        lines[-1]=lines[-1].rsplit(b',',2)[0]+b',1,1\n'
        path.write_bytes(b''.join(lines))
        m.require(src.read_bytes()!=path.read_bytes(),'mutation')
        try:
            setattr(m,name,path)
            rejected(m.records)
        finally:
            setattr(m,name,src)


def independent(lines):
    m.require(m.D*m.Y==sum(map(factorial,(14,17,24,143))),'fixed sum')
    counts=Counter()
    for row in DictReader(lines):
        for word in row['remaining_orders'].split():
            for ab in identities(word):
                i,j=map(sum,zip(*ab))
                counts['all']+=1
                m.require((2*i+3*j==15)==(row['weight15']=='1'),word)
                if 2*i+3*j==15:
                    m.require(i==j==3 and all(b<=1 for a,b in ab),'small')
                    counts['small']+=1
                if word in row['T3_wide'].split():
                    m.require(j<=2 and all(b<=1 for a,b in ab),'cube base')
                    if any(a*b for a,b in ab):
                        m.require(all(a<=1 for a,b in ab) and sum(a*b for a,b in ab)==1,'shared base')
                        m.require(i<=5-j,'shared count')
                        counts['shared']+=1
                    else:
                        m.require(sorted(a for a,b in ab if a)==[1,2],'coprime')
                        counts['coprime']+=1
                if word in row['T4_wide'].split():
                    counts['fourth']+=1
                    if max(b for a,b in ab)>1:
                        m.require(word=='823','exception')
                        for e,(a,b) in zip(map(int,word),ab):
                            m.require(12*(a-b)==5*(4-e)+e-20*(e==3),'ratio')
    m.require(counts=={'all':437,'small':112,'shared':14,'coprime':9,'fourth':12},counts)


if __name__=='__main__':
    m.records()
    independent(m.ORDERS.read_text().splitlines())
    with TemporaryDirectory() as tmp:
        audit(Path(tmp))
        corrupt(Path(tmp))
    print('437 allocations checked. Incomplete and corrupt records rejected.')
