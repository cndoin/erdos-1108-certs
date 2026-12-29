# Sharp two-prime exclusions for odd sums

These are [kernel-checked finite obstructions](../spectral/OddPairs.lean) with unrestricted tails. Let $F$ be an odd sum of distinct positive-index factorials. Equivalently, the least index is 1. For each row, $M$ does **not** divide $F$. Each of $M/p$ and $M/r$ divides some such sum, possibly a different one. The last column applies if $F=y^k$ with $k\ge2$ and $pr\mid y$.

| $p$ | $r$ | Forbidden $M$ | Last modulus $d!$ | Exponents still allowed by this test |
|---:|---:|---|---:|---|
| 3 | 5 | $3\cdot5$ | $5!$ | none |
| 3 | 7 | $3^2\cdot7$ | $7!$ | none |
| 3 | 11 | $3^{13}11^2$ | $27!$ | $2\le k\le12$ |
| 3 | 13 | $3^{25}13^4$ | $54!$ | $2\le k\le24$ |
| 3 | 17 | $3^{74}17^9$ | $153!$ | $2\le k\le73$ |
| 3 | 19 | $3^{45}19^5$ | $95!$ | $2\le k\le44$ |
| 5 | 7 | $5\cdot7$ | $7!$ | none |
| 5 | 11 | $5^2\cdot11$ | $11!$ | none |

In particular **every odd powerful sum** avoids simultaneous divisibility by the two primes in each of the four rows marked “none”. Both prime orders would be at least two, which is already enough for the forbidden modulus. This deduction does not require a common power exponent.

## Verification

At step $j$ maintain a prefix $a$ through $(j-1)!$. If $M\mid F$ then $\gcd(M,j!)\mid a$. Retain the prefix only on that condition and test both possible next digits. Start with $a=1$ at $j=2$. By the last step $M\mid d!$, so a surviving prefix is itself divisible by $M$, and closing with no more terms works.

* The forward induction is [survives_of_dvd](../spectral/MinimumTwo.lean). The reverse induction in [OddPairs.lean](../spectral/OddPairs.lean) constructs a finite set realizing an accepted prefix when the terminal factorial contains the modulus.
* The kernel checks all eight forbidden rows and sixteen reduced rows using the two recursions. The declarations are `odd_pair_order`, `odd_pair_power` and `odd_pair_sharp`. The power implication uses $M\mid(pr)^a$ for the larger of the two orders $a$ in a row, so $k\ge a$ contradicts the test.
* Run `python -B -S -O experiments/odd_pairs.py` to print examples for the weakened moduli and check them by summing the actual factorials. This recurrence divides the stored prefix by the current gcd.

For example, $3\cdot7$ divides $1!+2!+4!+5!=147$, while $3^2\cdot7$ cannot divide any odd word. The sharpness concerns divisibility by the moduli. There is no claim that every smaller exponent in the table occurs.
