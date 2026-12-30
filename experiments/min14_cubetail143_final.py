"""Cross-check the completed cubic interval, the prime orders and all power pairs."""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from math import gcd
from pathlib import Path
from sys import argv

import min14_cubetail143 as sieve
from min14_cubetail143 import K, LIMIT, OUTPUT, ROOT, RULES, U, Y, require
from min14_order1400_tests import words
from min14_radical143 import check_archives
from min14_six143 import check as factorial_check
from min14_twobase143 import two_bases

SCAN=ROOT/'min14_cubetail143_prefix.csv'
ORDERS=ROOT/'min14_cubetail143_orders.csv'
SEALED='5e09a9b01b2017097c91adf149ad3c61696a4a02fcd5380409466cf189b19596'


def enumerate_orders():
    # Rebuild all words from the weight bound, without an input list or
    # the order table's floor routine. Keep the greatest floor so far.
    rules={**RULES,(3,1):LIMIT}
    for w in words():
        room=Y-1
        bound=K
        for i,e in enumerate(w):
            d=gcd(*(w[:i]+w[i+1:]))
            for (m,r),h in rules.items():
                if d%m==0 and e%m==r:
                    bound=max(bound,h)
            room//=bound**e
        if room:
            require(max(w)<=9,'single digit encoding')
            yield ''.join(map(str,w))


def table():
    require(K**16>Y and LIMIT==182126*U,'cutoffs')
    require(Y<LIMIT**10 and Y<(183000*U)**3*LIMIT**7,'power pairs')
    fresh=set(enumerate_orders())
    old,targets=sieve.scope()
    require(old-fresh=={'433','73'} and fresh<old,'difference')
    require({w for w in old if sieve.test_floor(w,LIMIT)}==fresh,'ordered floors')
    counts=Counter()
    families=set()
    clean=set()
    yield 'exponents,original_50,decision,removed_here,remaining_orders,power_pairs'
    for r in DictReader(OUTPUT.read_text().splitlines()):
        code=r['exponents']
        before=set(r['remaining_orders'].split())
        after=before&fresh
        status=r['decision']
        pairs=[]
        if after:
            w=tuple(map(int,code))
            require(all(''.join(sorted(s))==code for s in after),'order label')
            canonical=all(e%2==0 or e%3==0 for e in w)
            require(canonical==(r['original_50']=='1'),'canonical')
            if canonical:
                clean.update(after)
            families.add(tuple(sorted({next(k for k in range(2,e+1) if e%k==0) for e in w})))
            for m in range(2,8):
                for n in range(m+1,16-m):
                    if two_bases(w,m,n):
                        pairs.append(f'{m}+{n}')
                        counts[m,n]+=1
        elif before:
            require(code=='37' and before=={'73'},'only lost multiset')
            status='cubic_tail'
        fmt=lambda ss:' '.join(sorted(ss))
        yield ','.join([code,r['original_50'],status,fmt(before-after),fmt(after),fmt(pairs)])
    require(counts=={(2,3):60,(2,5):13,(2,7):2,(3,4):6,(3,5):3,(4,5):1},'all pairs')
    require(len(families)==8 and len(clean)==199 and len(fresh)==420,'orders')
    require(len({''.join(sorted(w)) for w in clean})==30,'canonical multisets')


def verify(paths):
    require(sha256(SCAN.read_bytes()).hexdigest()==SEALED,'full scan')
    data=sieve.coverage([SCAN])
    require(len(SCAN.read_bytes().splitlines())==17654,'row count')
    for n,expected in [(4096,'c72f894b9d2efb14e5d324bc7192dafafac34cd922a4fc5d8542ce3b67a5b2a0'),
                       (5120,'375e6b4ec6599fe1bda020998535706e09f28005e373d41207a63e4b5424bdcb'),
                       (12288,'530c39f1b6158b6ecc114a6e7bf55526a3a4f45269b78b94a302751530f39789')]:
        prefix=b''.join(SCAN.read_bytes().splitlines(keepends=True)[:n+1])
        require(sha256(prefix).hexdigest()==expected,('recovery',n))
    if paths:
        require(sieve.coverage(paths)==data,'replay does not match')
    factorial_check()
    check_archives()
    sieve.apply(data)
    require(ORDERS.read_text().splitlines()==list(table()),'order table')
    print('Replays compared.' if paths else 'Archive checks only. Replay the sweeps separately.')


if __name__=='__main__':
    verify(argv[1:])
