"""Controls for the local exponent constraints. No abc input."""
import unittest
from min14_pair import lower_bound, enumerate_patterns
from min14_pair_check import check
from min14_pair_list import survivors


class TestBounds(unittest.TestCase):
    def test_distinct_exceptional_primes(self):
        # p^2 q^3 forces p > 10^14 and q > 10^16.
        self.assertEqual(lower_bound((2,3)),10**76)

    def test_overlapping_tests(self):
        # The prime with exponent 5 is exceptional modulo 2 and 3.
        # The other prime is exceptional modulo 5.
        self.assertEqual(lower_bound((5,6)),10**80*(10**13)**6)

    def test_nonexceptional_primes(self):
        self.assertEqual(lower_bound((2,2,3,3)),(4*10**10)**10)

    def test_gcd(self):
        self.assertNotIn((3,6),list(enumerate_patterns(9)))

    def test_false_count(self):
        with self.assertRaises(ValueError):
            check(143,[1259,476,461,456,455,9])

    def test_endpoints(self):
        for d in [142,143]:
            a=survivors(d)
            self.assertIn((2,)*7+(3,)*2,a)
            self.assertNotIn((2,)*8+(3,)*2,a)
            self.assertNotIn((2,)*9+(3,),a)
            self.assertNotIn((2,)*8+(5,),a)


if __name__=='__main__':
    unittest.main()
