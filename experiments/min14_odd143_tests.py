"""Verify the order changes without using propagated floors. Reject damaged sweep records."""
from csv import DictReader
from pathlib import Path
from tempfile import TemporaryDirectory

import min14_odd143 as m
from min14_odd143 import require
from min14_order1400_tests import rejected


def compare():
    before=list(DictReader(m.prev.ORDERS.read_text().splitlines()))
    after=list(DictReader(m.ORDERS.read_text().splitlines()))
    odd=set()
    for r,s in zip(before,after,strict=True):
        require(all(r[k]==s[k] for k in ('exponents','original_50','power_pairs','decision')),'list')
        kept=[]
        for w in r['remaining_orders'].split():
            es=tuple(map(int,w))
            if es.count(5)==2 and es.count(3)==1 and len(es)==3:
                i=es.index(3)
                if i<2:
                    require(m.K**5*m.A**8>m.Y,'cube prime must be largest')
                    continue
            kept.append(w)
            if all(e%2 for e in es):
                require(set(es)=={3,5} and es.count(3)+es.count(5)<=3,'odd exponents')
                odd.add(w)
        require(kept==s['remaining_orders'].split(),'independent orders')
        require(set(s['removed_here'].split())==set(r['remaining_orders'].split())-set(kept),'difference')
    require(odd=={'35','53','335','353','553'},'odd prime orders')


def damaged(folder):
    batch=folder/'batch'
    scalar=folder/'scalar'
    runs=m.BATCH.read_bytes().splitlines(keepends=True)
    for bad in (runs[:-1],runs+[runs[1]],runs[:2]+runs[1:2]+runs[3:],
                runs[:-1]+[runs[-1][:-2]+b'1\n']):
        batch.write_bytes(b''.join(bad))
        rejected(lambda:m.outputs(batch,m.SCALAR))
    scalar.write_bytes(m.SCALAR.read_bytes()+b'1\n')
    rejected(lambda:m.outputs(m.BATCH,scalar))
    rejected(lambda:m.outputs(m.ROOT/'min14_order5.csv',m.SCALAR))


if __name__=='__main__':
    m.check()
    compare()
    with TemporaryDirectory() as folder:
        damaged(Path(folder))
    print('Direct comparisons passed. Damaged and wrong-exponent sweeps rejected.')
