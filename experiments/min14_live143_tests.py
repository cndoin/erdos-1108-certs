"""Reconcile the entire d=143 audit with the earlier ascending enumeration."""
import csv
import io
import tempfile
import unittest
from contextlib import redirect_stdout
from math import gcd, prod
from pathlib import Path

from flint import fmpz
import min14_adjacent143 as adjacent
import min14_live143 as live
import min14_joint as old


def prior_route():
    rules = old.rules()
    rules.update(live.EXTRA)
    rules.update(live.HIGH)
    r = old.residual(143)
    prior = {es for d,es,x,ok in old.audit() if d == 143 and ok}
    for b,_ in live.PI[1:]:
        def passing(tests):
            return {es for es in prior
                    if prod(max(b*10**9,p)**e for e,p in zip(es,old.floors(es,tests))) < r}
        yield b, passing(old.rules()), passing(rules)


class LiveTests(unittest.TestCase):
    def test_reconcile(self):
        amounts = []
        for b,base,full in prior_route():
            amounts.append((b,len(base),len(full)))
            self.assertLessEqual(full,base)
        self.assertEqual(amounts,[(40,410,403),(150,319,309),(500,247,240),
                                  (800,236,221),(1000,236,218),(1800,205,191)])
        self.assertEqual(old.residual(143),live.R)
        rows = list(live.audit())
        self.assertEqual(len(rows),256)
        self.assertEqual(len(dict(rows)),256)
        self.assertEqual({es for es,x in rows if x<live.R},full)
        self.assertEqual({es for es in full if len(es)>=8},
                         {(2,)*7+(3,), (2,)*6+(3,3)})
        self.assertIn((2,3),full)
        self.assertEqual(max(map(sum,full)),18)

    def test_adjacent_characters(self):
        x = old.residual(142)
        y = fmpz(live.R)
        p = adjacent.P
        self.assertEqual([y.jacobi(m) for m in (p,x//p,x)],[-1,-1,1])
        targets = adjacent.certify()
        self.assertEqual(len(set(targets.values())),4)
        for e,z in targets.items():
            self.assertEqual(pow(z,e,p),pow(live.R,(p-1)//5,p))
        rows = [es for es,x in live.audit() if x<live.R]
        self.assertEqual([sum(sum(e%2 for e in es)==k for es in rows) for k in (1,2)],
                         [63,86])
        self.assertEqual([sum(len(es)==k for es in rows) for k in range(2,9)],
                         [12,50,59,41,20,7,2])

    def test_integer_bounds(self):
        self.assertEqual(live.lower((2,11)),10**234)
        self.assertEqual(live.lower((5,5,6)),live.B**10*(6*10**18)**6)
        self.assertGreater(live.lower((5,5,6)),live.R)
        self.assertEqual(live.lower((3,6,7)),live.B**9*10**126)
        self.assertEqual(live.lower((2,2,3,3)),live.B**10)
        self.assertLess(live.lower((2,3)),live.R)

    def test_local_classes_and_ranges(self):
        # Audit each modulus, CRT period, class count and unsigned padding bound.
        primes = [p for p in range(3,1201) if live.prime(p)]
        for name in ('min14_high143.csv','min14_extra143.csv'):
            with (live.ROOT/name).open() as f:
                for row in csv.DictReader(f):
                    q,e,h = (int(row[k]) for k in ('q','e','limit'))
                    stop = {3:67, 5:131, 7:197, 11:353}[q]
                    moduli = [q*q] + [p for p in primes if (p-1)%q == 0]
                    step, count = 2, 1
                    tail = []
                    for m in moduli:
                        self.assertEqual(gcd(live.R,m),1)
                        phi = q*(q-1) if m == q*q else m-1
                        c = pow(live.R,pow(e,-1,q),m)
                        coset = {c*pow(u,q,m)%m for u in range(1,m) if gcd(u,m)==1}
                        target = pow(live.R,phi//q,m)
                        self.assertEqual(coset,{z for z in range(1,m)
                                                if pow(z,e*(phi//q),m)==target})
                        if m<=stop:
                            step *= m
                            count *= len(coset)
                        else:
                            tail.append(m)
                    self.assertEqual((step,count),(int(row['step']),int(row['classes'])))
                    self.assertGreaterEqual(len(tail),9)
                    words = 1+h//step//64
                    self.assertLess(64*words*step,2**64)
                    self.assertLess(64*words,2**31)
                    self.assertGreater(64*words*step,h)

    def test_file(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            live.main()
        self.assertEqual(buf.getvalue(),(live.ROOT/'min14_live143.csv').read_text())
        rows = csv.DictReader(io.StringIO(buf.getvalue()))
        for row in rows:
            x = int(row['coefficient'])*10**int(row['power_of_ten'])
            self.assertEqual(int(row['passes']),int(live.D*x < live.S))

    def test_corrupt_coverage(self):
        lines = (live.ROOT/'min14_rough143.csv').read_text().splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'sample.csv'
            for bad in (lines[:-1], lines+lines[-1:], lines[:1]+lines[2:],
                        lines[:-1]+[lines[-1][:-1]+'1']):
                f.write_text('\n'.join(bad))
                with self.assertRaises(ValueError):
                    live.coverage(f)

    def test_corrupt_powers(self):
        lines = (live.ROOT/'min14_extra143.csv').read_text().splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'sample.csv'
            for bad in (lines[:-1], lines+lines[-1:], lines[:-1]+[lines[-1][:-1]+'1'],
                        [s.replace('1000000000000000000','1000') for s in lines]):
                f.write_text('\n'.join(bad))
                with self.assertRaises(ValueError):
                    live.power_rows(f, live.EXTRA)


if __name__ == '__main__':
    unittest.main()
