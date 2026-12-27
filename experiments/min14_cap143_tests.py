"""Cross-check the d=143 cap, including a fresh enumeration from the sum."""
import csv
import io
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from math import gcd, prod, factorial
from pathlib import Path

import min14_cap143 as cap
from min14_live143 import ROOT


def ascending(budget, start=2, es=()):
    if len(es)>=2 and gcd(*es)==1:
        yield es
    for e in range(start,budget+1):
        yield from ascending(budget-e,e,es+(e,))


def check_cost(es):
    # Use the gcd of all other entries and a separate table of the bounds.
    out = 1
    for i,e in enumerate(es):
        g = gcd(*(es[:i]+es[i+1:]))
        terms = [84*10**11]
        if g%2 == 0:
            terms.append(3*10**18)
        if g%3 == 0:
            terms.append(10**18)
        if g%5 == 0:
            terms.append({1:6*10**18,2:10**17,3:10**18,4:10**17}[e%5])
        if g%7 == 0:
            terms.append({1:10**15,3:2*10**17,4:10**17,6:10**18}.get(e%7,0))
        if g%11 == 0 and e%11 == 2:
            terms.append(10**18)
        out *= max(terms)**e
    return out


class CapTests(unittest.TestCase):
    def test_full_set(self):
        d = 959920164403200
        s = sum(factorial(n) for n in (14,17,24,143))
        self.assertEqual(s,d*cap.R)
        self.assertGreater((84*10**11)**18*d,s)
        expected = {es for es in ascending(17) if check_cost(es)*d<s}
        rows = list(cap.classify())
        self.assertEqual(len(rows),191)
        with (ROOT/'min14_live143.csv').open() as f:
            old = {tuple(map(int,r['exponents'].split())) for r in csv.DictReader(f)
                   if r['passes']=='1'}
        self.assertEqual({es for es,_,_ in rows},old)
        for es,x,_ in rows:
            self.assertEqual(x,check_cost(es))
        self.assertEqual(expected,{es for es,_,label in rows if label=='open'})
        self.assertEqual(Counter(map(len,expected)),{2:12,3:39,4:41,5:25,6:11,7:3})
        self.assertEqual({es for es in expected if len(es)==7},
                         {(2,)*(7-k)+(3,)*k for k in (1,2,3)})
        self.assertIn((2,3),expected)
        self.assertEqual(max(map(sum,expected)),17)
        self.assertEqual(max(map(max,expected)),11)

    def test_attribution(self):
        rows = list(cap.classify())
        self.assertEqual(Counter(t for _,_,t in rows),
                         {'prime_bound':55,'seventh':1,'square':4,'open':131})
        self.assertEqual({e for e,_,t in rows if t=='seventh'},{(3,7,7)})
        self.assertEqual({e for e,_,t in rows if t=='square'},
                         {(2,6,7),(4,4,7),(2,2,4,7),(2,2,2,2,7)})
        for es,_,label in rows:
            if label in ('seventh','square'):
                self.assertLess(cap.minimum(es,cap.B,cap.RULES),cap.R)
                self.assertLess(cap.minimum(es,1_800_000_000_000),cap.R)

    def test_prime_thresholds(self):
        rows = list(cap.classify())
        earlier = {es for es,_,_ in rows if cap.minimum(es,5750*10**9,cap.RULES)>=cap.R}
        self.assertEqual(len(earlier),11)
        self.assertTrue(all(sum(es)==17 and [k for k in es if k%2]==[3] for es in earlier))
        later = {es for es,_,reason in rows if reason=='prime_bound'}-earlier
        self.assertEqual(later,{es for es,_,_ in rows if sum(es)==18})
        self.assertEqual(len(later),44)
        self.assertEqual(Counter(sum(e%2 for e in es) for es,_,t in rows if t=='open'),
                         {1:48,2:49,3:27,4:6,5:1})

    def test_endpoints(self):
        for k,lo,hi in cap.cube_intervals():
            factor = cap.B**(14-2*k)
            self.assertEqual(lo,max(3*10**18,cap.B**k))
            self.assertLess(lo,hi)
            self.assertLess(hi**3*factor,cap.R)
            self.assertGreaterEqual((hi+1)**3*factor,cap.R)

    def test_output(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            cap.main()
        self.assertEqual(buf.getvalue(),(ROOT/'min14_cap143.csv').read_text())

    def test_damage(self):
        paths = [ROOT/('min14_'+s+'.csv') for s in ('extend143','square143','seventh143')]
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp)/'bad.csv'
            for i,path in enumerate(paths):
                data = path.read_text().splitlines()
                args = list(paths)
                args[i] = bad
                for lines in [data[:-1],data+data[-1:],data[:-1]+[data[-1][:-1]+'1'],
                              data[:1]+['0,'+data[1].split(',',1)[1]]+data[2:]]:
                    bad.write_text('\n'.join(lines))
                    with self.assertRaises(ValueError):
                        cap.check_ranges(*args)


if __name__=='__main__':
    unittest.main()
