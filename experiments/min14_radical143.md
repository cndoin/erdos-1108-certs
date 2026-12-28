# A fifth-power comparison for the fixed residual at d = 143

Write Y = (14! + 17! + 24! + 143!)/959920164403200, R = rad(Y),
U = 10^18 and K = 27 · 2^44. Here R contains **all** distinct primes,
including those of even exponent. It differs from the squarefree part
of Y used in the [previous calculation](min14_powerpairs143.md).

Assume Y is powerful. Then R^7 > Y K^6. Moreover, **if Y ≥ R^5**
the only possibility is

    Y = p³ q⁵ r⁷,     1 < r/p < 60.127,     Y/R^5 = (r/p)² < 3616,

where p, q, r are distinct primes and r ≤ 28559458501299527.
The comparison leaves the same 61 exponent lists open. It uses no
abc assumption and does not exclude d = 143.

## Two new local bounds

For positive integers z and w, allowing common factors, the scans give

| Equation | Strict lower bound on z | CRT pairs | Through 599 | Divisors of Y |
| --- | ---: | ---: | ---: | ---: |
| Y = z³ w⁷ | 183000 U | 3374526951120 | 68742179 | 0 |
| Y = z² w⁷ | 353 U | 6509316142 | 132499 | 0 |

For each modulus used, Y is a unit. In Y = z^e w^7 the necessary
condition is z in Y^a times the unit seventh powers, with a = 5 for
e = 3 and a = 4 for e = 2. This follows by raising the equation to
a and using ae ≡ 1 mod 7. Every z must also divide Y.

For e = 3 use the [signed CRT sweep](min14_cosets143.md) with

    T = 2·49·29·197·239·281·379·3 = 42751857147342
    C = 43·71·113·127·211·337     = 3115453868521.

Modulo T impose the conditions on Cv for 0 ≤ v < T. Modulo C impose
them on Th for 0 ≤ h < C. This gives 98703360 and 24883200 classes.
Each z in the search interval occurs for at most one pair and one
j in {0,1}, since the moduli are coprime and the upper bound is below CT.
Indeed choose v and h by the two congruences and subtract jCT from
Cv + Th to get z. In each [segment](min14_seven143.csv) traverse v
in decreasing order. The admissible h satisfy

    jCT − Cv < Th ≤ jCT + limit − Cv.

Binary searches initialize both endpoints for the first v of each
segment. Both endpoints then move only to the right. The five masks
use 421, 449, 463, 491 and 547. The full test covers all primes
through 599 and the initial modulus 49. Check Y mod z with GMP for
every local survivor. Empty segments in wrap zero are included.

The [controls](min14_seven143_test.cpp) independently enumerate the
congruences z^e w^7 = Y modulo the test moduli, count all e = 3 pairs
with the lists interchanged, and compare scalar and batched tests on
sample windows and synthetic data. For e = 2 the [second output](min14_seven143_test.csv)
comes from the scalar sweep with 3 on the other side of the CRT split.
A second full pass using the split above and bit masks checks the
combined pair and survivor counts and absence of divisors.

## Passing from prime bounds to R

Use the [archived factorial bound](min14_long143.csv) p_i > K and
the previous list tests. For each list of exponents e_i, take M = max e_i.
Whenever only e_i is nonzero modulo d and its remainder is t, one has
Y = p_i^t u^d. Apply all available bounds of that form and take the
largest strict floor h_i on p_i. The [integer check](min14_radical143.py)
uses the identity

    R^M = Y ∏ p_i^(M−e_i) > Y ∏ h_i^(M−e_i) = V.

The lists are nonconstant. Comparing V^7 with (Y K^6)^M proves the
first bound in all 61 cases. In particular R exceeds
6443430010885129277567926911037418402495477417.
For 59 lists the stronger comparison R^7 > Y K^7 holds. For example,
in (2,7) it follows from (353 U)^5 > K^7, whereas (352 U)^5 < K^7.
These 59 lists have R^5 > 8418071 Y by K^35 > 8418071^7 Y².

* In (3,7) write Y = z³ w⁷. The first scan gives z > 183000 U.
  Then w ≤ 181752640278388709727486 < z, and Y/R^5 = (w/z)² < 1.
* In (3,5,7), Y/R^5 = (r/p)². Distinct primes give r > p if
  Y ≥ R^5. Since (r/p)^7 = Y/(p^10 q^5) < Y/K^15, the stated
  decimal and integer bounds follow by raising to the seventh power.
  Also K^8 r^7 < Y gives the bound on r.

## Replay from experiments

Use a 64-bit Linux build with GMP and OpenMP. The two executables
include the shared sweep sources directly.

```sh
flags="-std=c++17 -O3 -march=native -fopenmp"
g++ $flags min14_seven143.cpp -lgmpxx -lgmp -o seven
g++ $flags min14_seven143_test.cpp -lgmpxx -lgmp -o control7
OMP_NUM_THREADS=8 ./seven > large.csv
./control7 > small.csv
python3 min14_radical143.py large.csv small.csv
```

Without arguments the Python checker verifies archived digests,
coverage, first survivors, older archives and the inequalities.
A full replay requires the two C++ runs and the prior computations
linked above, including the [long factorial replay](min14_long143.py).
Inverse checks alone do not certify the factorial residues.
