"""Checks for the d=142 proof and consistency with the live witness table."""
import unittest
from unittest.mock import patch

import min14
import min14_d142 as proof


class WitnessTests(unittest.TestCase):
    def test_same_certificate(self):
        self.assertNotIn(142,min14.OPEN)
        self.assertEqual(min14.WITNESS[142],proof.P)
        self.assertEqual(proof.verify(),38495442085381668902995181397125805924512670856187)

    def test_missing_factor(self):
        g, factors=proof.CERT[proof.P]
        with patch.dict(proof.CERT,{proof.P:(g,factors[:-1])}):
            with self.assertRaisesRegex(ValueError,'factor product'):
                proof.verify()

    def test_false_generator(self):
        with patch.dict(proof.CERT,{71887:(1,proof.CERT[71887][1])}):
            with self.assertRaisesRegex(ValueError,'order'):
                proof.verify()

    def test_wrong_unit(self):
        with self.assertRaisesRegex(ValueError,'valuation'):
            proof.verify(unit=proof.UNIT+1)

    def test_not_transferable_to_neighbor(self):
        with self.assertRaisesRegex(ValueError,'valuation'):
            proof.verify(indices=(14,17,24,143))


if __name__=='__main__':
    unittest.main()
