"""Check the 11 equation types and the map in both directions."""
import io
import unittest
from contextlib import redirect_stdout
from math import gcd, isqrt
from min14_cap143 import classify
from min14_factorial143 import ROOT, R, END
from min14_groups143 import ALLOWED, families, main, recover, split


class Groups(unittest.TestCase):
    def test_outer_exponents(self):
        data=families()
        self.assertEqual({s:len(v) for s,v in data.items()},{
            (2,3):50,(2,5):15,(2,7):5,(3,5):5,(3,7):2,(5,7):1,
            (2,3,5):17,(2,3,7):6,(2,3,11):1,(2,5,7):3,(3,5,7):1})
        old=[es for es,_,t in classify() if t=='open']
        outer={tuple(q for q,_ in split(es)) for es in old}
        self.assertEqual(outer,set(data)|{(2,3,5,7)})
        self.assertGreater(END**(2+3+5+7),R)
        for sig in data:
            self.assertIn({q:(1,) for q in sig},data[sig])

    def test_base_bounds(self):
        data=families()
        expected={(2,3):(6,4),(2,5):(4,2),(2,7):(3,1),(3,5):(3,2),
                  (3,7):(2,1),(5,7):(1,1),(2,3,5):(4,3,2),(2,3,7):(3,2,1),
                  (2,3,11):(1,1,1),(2,5,7):(2,1,1),(3,5,7):(1,1,1)}
        for sig,rows in data.items():
            self.assertEqual(tuple(max(sum(r[q]) for r in rows) for q in sig),
                             expected[sig])

    def test_unique_assignment(self):
        products=[q*m for q,ms in ALLOWED.items() for m in ms]
        self.assertEqual(sorted(products),list(range(2,12)))
        self.assertEqual(split((2,3,4,6,9,10)),((2,(1,2,3,5)),(3,(1,3))))
        self.assertRaises(ValueError,split,(3,6))
        self.assertRaises(ValueError,split,(1,3))
        self.assertRaises(ValueError,split,(2,13))

    def test_coprime_examples(self):
        # Synthetic bases only. No assertion about realizing a list for Y.
        for qs,rows in families().items():
            for row in rows:
                ps=iter([2,3,5,7,11,13,17])
                left=right=odd=kernel=1
                groups=tuple(sorted(row.items()))
                self.assertEqual(split(recover(groups)),groups)
                for q in qs:
                    base=1
                    for m in row[q]:
                        p=next(ps)
                        base*=p**m
                        left*=p**(q*m)
                        if (q*m)%2:
                            kernel*=p
                    self.assertEqual(gcd(base,right),1)
                    right*=base**q
                    if q%2:
                        odd*=base
                self.assertEqual(left,right)
                self.assertEqual(odd,kernel*isqrt(odd//kernel)**2)
                self.assertEqual(left,odd*isqrt(left//odd)**2)

    def test_table(self):
        buf=io.StringIO()
        with redirect_stdout(buf):
            main()
        self.assertEqual(buf.getvalue(),(ROOT/'min14_groups143.csv').read_text())


if __name__=='__main__':
    unittest.main()
