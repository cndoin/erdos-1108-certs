"""Independent controls for the residue filters and inclusive bound."""
import unittest
from unittest.mock import patch

import min14_kernel as k


class KernelControls(unittest.TestCase):
    def test_synthetic_cube_at_endpoint(self):
        real_factorial = k.factorial


        # Make b=C a genuine hit at the inclusive upper endpoint.
        # Use C^3*t^2 with t*C = 1 mod STEP
        # and modulo the remaining primes as well.
        from math import prod
        modulus = 8 * prod(k.PRIMES)
        t = pow(k.C, -1, modulus)
        r = k.C**3 * t**2
        with patch.object(k, 'LIMIT', k.C), patch.object(
            k, 'factorial', lambda n: k.D*(r-k.C) if n == 89 else real_factorial(n)
        ):
            with self.assertRaisesRegex(ValueError, '^646354171$'):
                k.verify((89,))

    def test_wrong_prefix(self):
        with patch.object(k, 'C', k.C+1):
            with self.assertRaisesRegex(ValueError, 'prefix'):
                k.verify((89,))


if __name__ == '__main__':
    unittest.main()
