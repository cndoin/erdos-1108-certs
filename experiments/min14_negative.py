"""Check the verifier fails closed, including with Python -O."""
import unittest
from unittest.mock import patch
import min14


class NegativeTests(unittest.TestCase):
    def test_missing(self):
        with patch.dict(min14.WITNESS):
            del min14.WITNESS[50]
            with self.assertRaisesRegex(ValueError, 'coverage'):
                min14.verify(False)

    def test_composite(self):
        with patch.dict(min14.WITNESS, {50: min14.WITNESS[50]**2}):
            with self.assertRaisesRegex(ValueError, 'not prime'):
                min14.verify(False)

    def test_wrong_valuation(self):
        with patch.dict(min14.WITNESS, {50: 2003}):
            with self.assertRaisesRegex(ValueError, 'wrong valuation'):
                min14.verify(False)

    def test_overlap(self):
        with patch.object(min14, 'OPEN', min14.OPEN+(50,)):
            with self.assertRaisesRegex(ValueError, 'coverage'):
                min14.verify(False)


if __name__ == '__main__':
    unittest.main()
