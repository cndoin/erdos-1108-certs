"""Verify both independent band ledgers and require matching coverage."""
from csv import reader
from hashlib import sha256
from pathlib import Path
from check_bands import check, require

ROOT=Path(__file__).resolve().parent

def compare(first,second):
    a=check(first)
    b=check(second, reverse=True)
    require(a==b==([99999996,3258651881,101701413309],[645,689]),'totals')
    with first.open(encoding='utf-8-sig') as f, second.open(encoding='utf-8-sig') as g:
        x,y=reader(f),reader(g)
        require(set(next(x)[7:]).isdisjoint(next(y)[7:]),'overlapping final primes')
        for i,(p,q) in enumerate(zip(x,y,strict=True),1):
            require(p[:7]==q[:7],f'band {i}')
    return a

def main():
    first,second=(ROOT/name for name in ('one_large.csv','reverse_bands.csv'))
    print('400 matching bands:',*compare(first,second))
    for path in (first,second):
        print(path.name,sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':main()
