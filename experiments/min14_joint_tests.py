"""Regression checks for the combined exponent restrictions."""
import unittest
import tempfile
from pathlib import Path
from min14_joint import rules, minimum, floors, residual, audit
from min14_joint_check import replay, ROOT


class JointTests(unittest.TestCase):
    def test_composite_order(self):
        tests = rules()
        for d in (142,143):
            r = residual(d)
            self.assertLess(minimum((4,9),{k:v for k,v in tests.items() if k[0]!=9}),r)
            self.assertEqual(floors((4,9),tests),(10**18,10**18))
            self.assertGreater(10**234,r)

    def test_coupled_improvement(self):
        tests = rules()
        self.assertEqual(floors((5,11),tests),(10**13,10**16))
        for d in (142,143):
            r = residual(d)
            self.assertLess(10**(5*13+11*15),r)
            self.assertLess(10**(5*10+11*16),r)
            self.assertGreater(minimum((5,11),tests),r)

    def test_no_double_count(self):
        self.assertEqual(floors((2,2,3,3),rules()),(40_000_000_000,)*4)
        self.assertEqual(floors((3,6,7),rules())[2],10**16)
        self.assertEqual(floors((3,6,7),rules())[0],40_000_000_000)

    def test_nine_prime_cases(self):
        rows = list(audit())
        for d in (142,143):
            kept = {es for i,es,_,ok in rows if i==d and ok and len(es)==9}
            self.assertEqual(kept,{(2,)*(9-j)+(3,)*j for j in (1,2,3)})

    def test_mutated_table(self):
        text=(ROOT/'min14_joint_patterns.csv').read_text()
        with tempfile.TemporaryDirectory() as td:
            path=Path(td)/'data.csv'
            path.write_text(text.replace(',0\n',',1\n',1))
            with self.assertRaises(ValueError):
                replay(path)
            path.write_text(text[:text.strip().rfind('\n')])
            with self.assertRaises(ValueError):
                replay(path)


if __name__=='__main__':
    unittest.main()
