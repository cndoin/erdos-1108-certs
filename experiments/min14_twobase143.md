# Two-base power tests at d = 143

Let Y = (14! + 17! + 24! + 143!)/959920164403200. For **all positive
integers x,y**, allowing common factors, the following are impossible:

    Y = x³ y⁸
    Y = x⁵ y⁶

This removes (3,8) and (5,6) from the [previous 72](min14_cube127.md).
The [updated audit](min14_twobase143_lists.csv) leaves **70 exponent
lists in 10 canonical families**, including **32** in the canonical
coprime square-cube family. This unconditional computer-assisted result
leaves (14,17,24,143) unresolved. It does not require abc.

## Proof for the two equations

Write U = 10^18. For Y = z^e w^q and a modulus m coprime to Y, both
bases are units. If r is the least positive residue of −e modulo q,
then Y z^r must be a unit q-th power modulo m. This works also for
composite q and m. The [four scans](min14_twobase143.csv) test all
integers 1 ≤ z ≤ h U, using the fixed Y. Each gives zero hits, hence
the strict lower bound z > h U in that equation.

| q | e | h | Progressions | In range after masks | Hits |
|---:|---:|---:|---:|---:|---:|
| 9 | 2 | 1400 | 340623360 | 560247 | 0 |
| 8 | 3 | 841000 | 1425029760 | 18824380 | 0 |
| 6 | 5 | 100000 | 345945600 | 8350255 | 0 |
| 5 | 6 | 40 | 1006387200 | 16464514 | 0 |

For the first equation, Yy = (xy³)³. The earlier [cube scan](min14_cube127.csv)
gives y > 127 U. Thus x ≤ 840290654807674010924290, contradicting
x > 841000 U from the eighth-power scan. Equivalently,

    (841000 U)³ (127 U)⁸ > Y.

For the second equation, the sixth-power test gives x > 100000 U.
This forces y ≤ 39867566570606443130, contradicting y > 40 U from
the fifth-power test. Here the comparison is

    (100000 U)⁵ (40 U)⁶ > Y.

These arguments need only the stated local scans and exact arithmetic.
No prime lower bound or historical list is needed for either contradiction.

## Consequences for the coprime family

Use K = 27 · 2^44 and the [factorial and square-class bounds](min14_frontier143.md).
Every prime of Y exceeds K and its squarefree part exceeds 24 U.

* In Y = x² y⁹ the ninth-power scan gives x > 1400 U. Since (1400 U)^11 > Y,
  we have y ≤ 1398678931258800251331 < x. Both bases must be prime.
  Indeed y > 1 since Y is nonsquare, and K^18 > Y forces y to be prime.
  The squarefree part is then y, so a composite x would give
  Y > K⁴ (24 U)⁹ > Y. The list (2,9) stays open.
* In the [canonical classification](min14_base143.md), the case
  A = p⁴ with B prime is gone. The only remaining occurrence of an
  eighth power as an exact prime exponent is (2,3,8). If A itself
  is a perfect power it must now be the square of a squarefree integer
  with one or two prime factors.
* Write D = rad(Y), the product of its distinct primes. For (2,9),
  D⁹ = Y x⁷ and D² = Y/y⁷. Thus **195 · 10^40 < D < 3 · 10^48**.
  For each of the other 31 coprime square-cube lists **D > 10^51**.
  To verify this take M = max e_i and use
  D^M = Y ∏ p_i^(M−e_i). The checker substitutes K for each prime,
  increasing the floor to 24 U for a unique odd exponent and 127 U
  for a unique nonmultiple of 3 congruent to 2 modulo 3. A unique
  exponent 2 modulo 9 with all others divisible by 9 gets 1400 U.
  The checker takes the maximum applicable bound in each position.

## Audit of arbitrary two-base representations

For Y = a^m b^n with 2 ≤ m < n, both bases exceed one and gcd(m,n)=1
by the earlier [nonpower witnesses](min14_live143.py). Also m+n ≤ 15
since Y < K^16. Each exponent e must be representable as mi+nj for
nonnegative i,j, independently for every prime. This condition also
suffices for representing an integer with that list, by assigning i,j
copies to the respective bases. In the CSV, m+n denotes the pair,
and each row records the possible pairs before the two exclusions.

| Pair | 2+3 | 2+5 | 2+7 | 2+9 | 3+4 | 3+5 | 3+7 | 4+5 | 4+7 | 5+7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Open lists | 70 | 20 | 6 | 1 | 10 | 3 | 2 | 3 | 1 | 1 |

Counts overlap. Every integer exponent ≥ 2 is a sum of twos and threes,
so 2+3 covers all 70 if common factors are allowed. Exactly 32 have
canonical family (2,3), where even exponents go to the square first.

## Coverage and replay

The [scanner](min14_twobase143.cpp) cancels the denominator incrementally
from 143! and adds the reduced prefix 646354171. It checks that Y is
a unit for each modulus. For each case the vector in cases() is the
ordered list of initial moduli. From a representative a modulo s, the
lifts a + sk for 0 ≤ k < m visit all residues modulo the next m because
gcd(s,m)=1. Keep precisely the admissible lifts. The final lift is
streamed. The 16 rows per case partition the resulting progression
indices into consecutive half-open ranges.

For the final period T and each representative a, mask bit k tests
a + kT against the moduli in the template following Words. The code
checks at compile time that 64 · Words · T exceeds the endpoint.
It drops padding above the endpoint and tests the remaining primes
congruent to 1 modulo q through 997. Initial products before the
last lift fit in 64 bits. The eighth-power period 237495992832207164640
requires 128 bits. Final lift arithmetic and candidates use 128 bits.

The [controls](min14_twobase143_test.cpp) compute Y directly with GMP
and enumerate z^e w^q modulo each m to verify the local rules.
They check class counts, all mask bits, 2048 scalar rows per case and
artificial hits at the inclusive boundary and in the padding.

First replay the [earlier calculations](min14_cube127.md) for the full
classification. In experiments on 64-bit Linux with GCC, GMP and
Python 3.11+ run:

```sh
set -eu
tmp=$(mktemp -d)
for n in min14_twobase143 min14_twobase143_test; do
  g++ -std=c++17 -O3 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_twobase143_test"
OMP_NUM_THREADS=8 "$tmp/min14_twobase143" > "$tmp/replay"
python -S -O min14_twobase143.py "$tmp/replay"
```

The recorded run also used -mprefer-vector-width=512 on AVX-512.
The [Python checker](min14_twobase143.py) alone checks the archived
counts, exact inequalities and classification. Establishing zero hits
requires the C++ scans.
