"""Regression tests for the conditional minimum-14 reduction."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from min14_abc import no_power
from min14_abc_check import replay


class Checks(unittest.TestCase):
    def test_roots(self):
        for n in [27, 121, 109**37]:
            self.assertFalse(no_power(n))
        self.assertTrue(no_power(20))

    def test_reject_bad_inferences(self):
        csv = Path(__file__).with_name("min14_abc.csv").read_text()
        with TemporaryDirectory() as directory:
            path = Path(directory)/'mutated.csv'
            for old, new in [
                ('89,6,32,0', '89,6,32,1'),
                ('149,12,49,0,10,18', '149,12,49,0,10,13'),
                ('117,9,41', '117,8,41'),
                ('132,10,44,0,3', '132,10,44,0,9'),
            ]:
                with self.subTest(row=old):
                    self.assertIn(old, csv)
                    path.write_text(csv.replace(old,new))
                    with self.assertRaises(ValueError):
                        replay(path)


if __name__ == '__main__':
    unittest.main()
