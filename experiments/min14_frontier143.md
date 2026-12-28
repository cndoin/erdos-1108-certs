# The recovered 143 factorial run and the square-class extension

Write Y = (14! + 17! + 24! + 143!)/959920164403200 and H = 2^44.
The [completed long run](min14_long143.csv) and [three more intervals](min14_tail143.csv)
give **74 open exponent lists in 10 coprime families**, including **33**
in the canonical Y = A² B³ family. These are computer-assisted necessary
conditions. They do not decide whether Y is powerful. No abc hypothesis
or Lean formalization is used.

## Evidence

The earlier run left a complete output prefix from the header through
21H = 369435906932736. It was recovered with the matching source
[at 59f0f6c](https://github.com/cndoin/erdos-1108-certs/blob/59f0f6cd424fb6c38d49ded523baac10734fa04c/experiments/min14_factorial143.cpp).
The first 15 lines agree byte for byte with the [4H archive](min14_factorial143.csv).
The [checker](min14_long143.py) verifies every index, canonical range, gcd,
inverse product, the ten direct controls and a digest of the recovered bytes.
The digest protects against accidental changes. The mathematical input for
each large residue is the original C++ computation by [interpolation](min14_factorial143.md).
The program flushes a row only after the product and inverse checks at
that endpoint. It needs no values from subsequent tiles for that row.
The separate direct check at the last sample of block 27 is not part of
the recovered prefix. No inference uses a timeout or a forecast.

A fresh run of the unchanged C++ program reproduced the recovered
prefix byte for byte on 2026-12-28. This includes both the residue and
inverse for each checkpoint. SHA-256 of the output including the header,
ten small controls and the indicated number of large rows:

| Last row | SHA-256 |
|---|---|
| 20H | `ae1793da9a9583c41acd3f1543543b2ef63149e30a8239bdfeaa7ac74e793bbf` |
| 21H | `8a2a25532959df1d750699d6bc6e663b9e585d50c65b1130b3195a446929f123` |

The fresh run continued through **27H = 474989023199232** and exited
successfully. Its full 38-line file has SHA-256
`50c7367bcf8577865a62f6894430006007eaca45ced6706c3150aada87c1594a`.
This includes the six new rows for 22H through 27H. The original C++
code compared the final interpolated sample with a direct product.
All 37 residue and inverse pairs passed the Python checks.

The [square scan](min14_pair_square18.cpp) continues the [previous
21 intervals](min14_threshold143.md) with the same classes, filters and
128-bit translations over (21,22], (22,23], (23,24] in units of 10^18.
The [controls](min14_pair_mask_check.cpp) now include all 24 intervals.
Counts through 89 and 139 for the last three total 10869341489 and 9724809.
For b the squarefree part of Y, Y/b is a square, so b is 3 modulo 8
and passes the nonzero square-class tests against Y for every odd prime
through 599. The pair scan includes 143. Zero hits in each interval imply
b > 24 · 10^18.

## Two ways to obtain the same list

[Every original row](min14_frontier143.csv) is marked at its first
exclusion, applying the prime bound before the last three intervals.
If z is the unique odd exponent, its prime is b. Otherwise set z=0.
With m equal to the sum of the other exponents (all exponents if z=0),
prime bound K and squarefree bound L, we must have Y > K^m L^z.

| Inputs | All lists | A² B³ | Types |
|---|---:|---:|---:|
| Through 19H, L = 21 · 10^18 | 106 | 50 | 11 |
| 20H, same L | 84 | 43 | 10 |
| 21H, same L | 75 | 34 | 10 |
| 21H, L = 24 · 10^18 | 74 | 33 | 10 |

The 22 lists lost at 20H have weight 16 and include the only type
(2,3,11). The next nine have one cube and even weight 12. The last
list is (2,2,9). In fact **20H suffices** with the new square scan.
For K = 351843720888320 the greatest integers x with K^m x^z < Y are

| m | z | x |
|---:|---:|---:|
| 12 | 3 | 22344650699345750939 |
| 4 | 9 | 23978015620102960484 |

Both are below 24 · 10^18. This rules out the lone ninth power with two
squared primes without needing a factorial calculation through 27H.

The completed run gives a second way to exclude (2,2,9) using just
the older L = 21 · 10^18. At 26H the old comparison still leaves 75
lists. At 27H the largest integer x with (27H)^4 x^9 < Y is
20983944041803268458, strictly below the older L. The same 74 rows
remain in both calculations. This exclusion is counted only once.

A shorter independent enumeration starts at 20H with **no historical
list**. Since K^16 > Y, there are at most 15 prime factors counted with
multiplicity. The [small modular witnesses](min14_live143.py) rule out
a common exponent divisor. Enumerating multisets of at least two entries
≥ 2, gcd one and weight ≤ 15 gives 108. The squarefree bound leaves 80.
For the six additional exclusions, if only e is nonzero modulo q, the
prime carrying e satisfies the local test for (q, e mod q). Apply the
following strict floors together with K and the squarefree bound.

| List | Exponent to raise | q | Strict lower bound for its prime |
|---|---|---|---|
| (3,10) | 10 | 3 | 10^18 |
| (3,3,8) | 8 | 3 | 2 · 10^18 |
| (3,11) | 11 | 3 | 2 · 10^18 |
| (5,8) | 8 | 5 | 10^18 |
| (6,7) | 6 | 7 | 10^18 |
| (5,9) | 5 and 9 | 3 and 5 respectively | 2 · 10^18 and 10^17 respectively |

These use the [extra](min14_extra143.csv), [mixed](min14_mixed143.csv)
and [joint](min14_joint.csv) scans, weakening the mixed cube bound from
5 to 2 in units of 10^18. For (3,10) the product is at least
(24 · 10^18)^3 (10^18)^10. For (5,9) both tests are used simultaneously.
Each lower product exceeds Y.

Of the 80 lists, 35 have even entries and odd entries restricted to 3
and 9, with both parities present. Only the first two rows of the table
are in this family. Thus **the square and cube family needs only the
square and cube scans** beyond the factorial bound and nonpower checks.
Writing B = U V³ as in the [canonical assignment](min14_groups143.md),
the only surviving possibilities with V > 1 are (2,9) and (2,3,9).
In either A is prime and exceeds 5 · 10^18 by the mixed cube test.
Across all families the maximum number of distinct primes is six.
At six the exponents must be squares and cubes with one, two or three
cubes. In particular the two-prime list (2,3) is still open.

## Replay

First follow the [previous instructions](min14_threshold143.md) for
the earlier scans and their prerequisites. The same long run can be
used for both comparisons. In experiments on 64-bit Linux with GMP,
GCC and Python 3.11+ run the following. The large replay can take hours.
A Python check without the separate C++ output checks file consistency
only and cannot establish the factorial residues or the absence of hits.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=7
for n in min14_pair_mask_check min14_pair_square18 min14_factorial143; do
  g++ -std=c++17 -O3 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_pair_mask_check"
"$tmp/min14_pair_square18" --tail3 > "$tmp/tail"
diff -u min14_tail143.csv "$tmp/tail"
"$tmp/min14_factorial143" --test
"$tmp/min14_factorial143" --long > "$tmp/run"
python -S -O min14_long143.py "$tmp/run"
python -S -O min14_frontier143.py > "$tmp/lists"
diff -u min14_frontier143.csv "$tmp/lists"
python -S -O min14_frontier143_tests.py
```
