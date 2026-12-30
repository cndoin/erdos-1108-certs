"""Check all intervals by a second reconstruction and reject damaged odd products."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

import min14_exact143 as x
from min14_order1400_tests import rejected


def audit(folder,raw):
    w=x.w
    (folder/w.PROG.name).write_bytes(raw)
    for src,dst in ((x.FACTS,w.FACTS),(x.m.UNITS,w.UNITS),(w.old.FACTS,w.old.FACTS)):
        copyfile(src,folder/dst.name)
    js='min14_wheel143_audit.cjs'
    copyfile(x.ROOT/js,folder/js)
    run(['node',folder/js],check=True)


def corrupt():
    lines=x.PROG.read_bytes().splitlines(keepends=True)
    for bad in (lines[:-1],lines+[lines[-1]],lines[:6]+lines[7:],lines[:7]+lines[6:]):
        rejected(lambda:x.assemble(b''.join(bad)))
    for i in (6,13):
        for j in range(6):
            row=lines[i].decode().strip().split(',')
            row[j]=str(int(row[j])+1)
            bad=b''.join(lines[:i])+(','.join(row)+'\n').encode()+b''.join(lines[i+1:])
            rejected(lambda:x.assemble(bad))


if __name__=='__main__':
    raw=x.check()
    with TemporaryDirectory() as tmp:
        audit(Path(tmp),raw)
    corrupt()
    print('Damaged odd intervals rejected.')
