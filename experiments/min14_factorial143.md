# Factorial congruences and the remaining d = 143 patterns

Put Y = (14! + 17! + 24! + 143!)/959920164403200. The denominator is
powerful and coprime to Y. The [previous calculation](min14_cap143.md)
left 131 exponent multisets for Y. The following unconditional computation
leaves **106**. It does not establish whether Y is powerful. No abc
inequality is used and this is not a Lean proof.

## A different certificate for the prime bound

Let K = 2^46 = 70,368,744,177,664. The [congruence calculation](min14_factorial143.cpp)
computes a residue r of K! modulo Y and an integer s with r s = 1
modulo Y. Every prime at most K divides K!, so every prime divisor of
Y exceeds K. The [table](min14_factorial143.csv) includes r and s for
four large factorials and ten small controls. Checking the inverse by
itself is insufficient. Recompute the factorials as described below.

For a positive integer d write

    F_d(x) = product of (d x + j) for 1 ≤ j ≤ d.

These polynomials satisfy F_1(x) = x + 1 and
F_(2d)(i) = F_d(2i) F_d(2i+1). Given F_d(0), …, F_d(d), interpolate
through 4d+1 and pair the terms to obtain all required samples of
F_(2d). At width w = 2^22 multiply the first t w samples of F_w.
The product is (t w²)! for t = 1, 2, 3, 4.

This uses the classical consecutive Lagrange interpolation formula
described in the [2019 fast factorial note](https://kennysoft.github.io/infossm.github.io/blog/2019/09/17/fast-factorial-calculation/).
The fixed modulus Y need not be prime. For i > d the formula is

    F_d(i) = (product of (i-j) for j=0..d)
             × sum over j=0..d of
               F_d(j) (-1)^(d-j) / (j! (d-j)! (i-j)).

This is an identity over the rationals. It holds modulo Y after
clearing the denominators and checking they are units. All sample
differences are small. The code checks the return value of each
GMP inversion and multiplies back modulo Y, including the inverse of
d! at each stage. It never invokes Fermat's little theorem modulo Y.
The product in front of the sum starts at (d+1)! and changes by
the ratio i/(i-d-1) when advancing from i−1 to i.

For the sum use ordinary polynomial multiplication of the weighted
samples with the sequence 0, 1, 1/2, 1/3, … in the residue ring.
The C++ code groups coefficients into tiles and uses Kronecker
substitution in GMP. Each slot contains 25 limbs of 64 bits.
No carry can cross a slot because (w+1)(Y−1)² < 2^1600.
At output tile j all products of input tiles with indices summing to
j are added to the unconsumed high part of the previous tile. Higher
tile indices cannot affect these coefficients. The test mode uses a
tile length of 73 to exercise partial tiles, and compares every sample
to its direct product at widths through 512.

## Consequences for the lists

The [audit](min14_factorial143_patterns.csv) gives the final lower
product and the first decisive test in the order below. An integer
in the last column is a factorial checkpoint. Each base has the largest
of its applicable strict lower bounds. Products are compared as integers.

| Bound or condition added | Newly excluded | Still possible |
|---|---:|---:|
| K = 2^44 | 4 | 127 |
| K = 2^45 | 3 | 124 |
| K = 3 · 2^44 | 10 | 114 |
| K = 2^46 | 0 | 114 |
| Squarefree part > 7 · 10^18 | 6 | 108 |
| Seventh powers with residue 2 | 1 | 107 |
| Cubes with residue 2 | 1 | 106 |

At the first checkpoint four lists have a single square and other
exponents summing to 15, all multiples of 3 or all multiples of 5.
The prime of the square exceeds 10^18 in the cubic case. In the fifth
power case it exceeds 10^17. At the second checkpoint three lists
have a single fourth power and other exponents divisible by 3 summing
to 12. The prime of the fourth power exceeds 10^18. At the third
checkpoint (3 · 2^44)^17 > Y removes every remaining list of total
exponent 17. The next three comparisons use the full bound K = 2^46.

* In six lists the single odd entry is a 5 and all other entries sum
  to 10. Its prime is the squarefree part, so the lower product is
  K^10 (7 · 10^18)^5 > Y.
* In (2,7,7), Y = z² u⁷ forces z > 24 · 10^18. The lower product is
  K^14 (24 · 10^18)^2 > Y.
* In (3,3,8), Y = z² u³ with z the eighth-power prime forces
  z > 5 · 10^18. The lower product is K^6 (5 · 10^18)^8 > Y.

None of these last eight exclusions follows from either the larger
prime bound alone or just the new local tests with the old prime bound.

## Local checks

The [square scan](min14_pair_square18.cpp) adds
[four adjacent intervals](min14_upper143.csv) to the earlier coverage
through 3 · 10^18. Each is open on the left and closed on the right.
The [mask controls](min14_pair_mask_check.cpp) cover every shift. The
[power check](min14_joint.cpp) supplies the [two further bounds](min14_mixed143.csv).
The proof of the coset tests and the progression coverage appears in
the [joint notes](min14_joint.md). Only d = 143 is active in these two
rows. For q = 3 and 7 the moduli are q² and all primes m ≤ 1200 with
q dividing m−1. Both residue construction methods must agree. They
share the final traversal. The bound 24 · 10^18 exceeds 2^64, so both
the limit and the lifted candidate are computed with unsigned 128-bit
arithmetic. The tests check the remaining 64-bit intermediates.

## Independent enumeration and limits

The previous small modular witnesses exclude perfect powers of Y.
A new enumeration starts from nondecreasing lists with entries at least
2, gcd one and sum at most 16 since K^16 < Y < K^17. For each entry e
let g be the gcd of all other entries. If q divides g and e has residue
a modulo q, the corresponding prime must exceed the bound for (q,a).
The following eight bounds suffice for the final set, without the
earlier prime enumeration. For q = 2 use the squarefree part.

| q | a and strict lower bound |
|---:|:---|
| 2 | 1 → 7 · 10^18 |
| 3 | 1 → 10^18, 2 → 5 · 10^18 |
| 5 | 1 → 6 · 10^18, 3 → 10^18, 4 → 10^17 |
| 7 | 2 → 24 · 10^18, 6 → 10^18 |

This gives the identical set as updating the historical 131 rows.
For 2, 3, 4, 5, 6, 7 distinct primes the counts are 12, 34, 33, 18, 7, 2.
With seven primes only six squares and one cube or five squares and two
cubes survive. In particular the two-prime list (2,3) remains possible.

The [coprime power equations](min14_groups143.md) organize the 106
lists into 11 disjoint types and give bounds for the individual bases.

In the seven-prime cases let b be the product of the k cubed primes.
Since b³ K^(14−2k) < Y, the following integer bounds hold.

| k | Strict lower bound for b | Inclusive upper bound for b |
|---:|---:|---:|
| 1 | 7 · 10^18 | 13965406687091094337144 |
| 2 | K² | 23803461733336672464558596488620 |

In the second row the smaller cubed prime is at most 4878879147236245,
and the larger is at most 338267536411313105 by division by K+1.
In both rows b is 3 modulo 8 and must have the two negative
[Jacobi signs](min14_adjacent143.py) from d=142.

A separate SymPy attempt to find a direct valuation-one witness reached
a 30-minute limit. No inference is drawn from that run.

## Replay

First reproduce the historical [local bounds](min14_cap143.md) and
the 131-row input. In experiments use 64-bit Linux, GCC with OpenMP,
GMP with 64-bit limbs, and Python 3.11+. The full arithmetic is
memory-intensive and the scans can take a long time. The transient
files below are placed in a temporary directory.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=6
for n in min14_factorial143 min14_pair_square18 min14_pair_mask_check min14_joint; do
  g++ -std=c++17 -O3 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_factorial143" --test
"$tmp/min14_factorial143" > "$tmp/products"
diff -u min14_factorial143.csv "$tmp/products"
"$tmp/min14_pair_mask_check"
"$tmp/min14_pair_square18" --upper > "$tmp/squares"
diff -u min14_upper143.csv "$tmp/squares"
"$tmp/min14_joint" --143-mixed > "$tmp/powers"
"$tmp/min14_joint" --143-mixed --euler > "$tmp/euler"
diff -u "$tmp/powers" "$tmp/euler"
diff -u min14_mixed143.csv "$tmp/powers"
python -S -O min14_factorial143.py > "$tmp/lists"
diff -u min14_factorial143_patterns.csv "$tmp/lists"
python -S -O min14_factorial143_tests.py
```
