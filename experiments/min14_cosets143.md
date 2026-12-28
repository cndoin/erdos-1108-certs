# Six further exclusions from the 70 lists at d = 143

For S = 14! + 17! + 24! + 143!, put Y = S/959920164403200.
The denominator is powerful and coprime to Y. The checks below give
**64 open exponent lists in nine canonical families**, including **31**
in the coprime square-cube family. This is an unconditional
computer-assisted restriction. It leaves the powerfulness of S open.

The baseline is the [two-base result](min14_twobase143.md). The tests
for (3,8) and (5,6) below independently check earlier exclusions and
are counted only once. The [row audit](min14_cosets143_lists.csv)
records each of the 70 input lists, prime bounds, admissible base
pairs allowing overlaps and the first new exclusion.

## Structural consequences

* If Y is four-full (each prime exponent is at least four), then
  **Y = p⁴ q⁵ for distinct primes** p > 2900 U and q > 110000 U,
  where U = 10^18. Among the 64 lists, 50 have minimum exponent two,
  13 have minimum three and only (4,5) has a larger minimum.
* In the canonical family Y = A² B³, even exponents go into A first.
  Either **A has a prime of multiplicity one**, or A is the square
  of a squarefree number with one or two prime factors, and B is
  squarefree. In the second case the only lists are (3,4), (3,3,4),
  (3,4,4), (3,3,3,4) and (3,3,4,4). Previously A could also have
  multiplicities (2,3) without being a square. This required (3,4,6).

* For any fixed 2 ≤ m < n with n ≥ 4, if Y = x^m y^n, the two
  bases are uniquely determined, even allowing common primes.
  The base y is squarefree with at most two primes. If m ≥ 3
  then x is also squarefree. In all cases gcd(x,y) is 1 or prime.

In particular the previous 32 coprime square-cube cases lose one
case with B prime. The counts for B of multiplicity type (1), (1,1),
(1,1,1), (1,1,1,1), (3), (1,3) are now 14, 9, 5, 1, 1, 1.

## Inequalities

Let K = 27 · 2^44 = 474989023199232. The [factorial run](min14_frontier143.md)
gives p > K for every prime of Y. The squarefree part exceeds 24 U.
Write H(d,e) for a strict bound, in units U, on **divisors z of Y**
for which Y = z^e w^d with positive integral w. Each entry is an
actual inclusive scan endpoint. If all but one exponent are multiples
of d and the exceptional exponent is e modulo d, its prime can be z.

| d | e | H(d,e) | Use |
|---:|---:|---:|---|
| 5 | 2 | 10 | seventh-power prime in (5,7) |
| 7 | 5 | 100 | fifth-power prime in (5,7) |
| 4 | 3 | 1800 | seventh-power prime in (4,7) |
| 7 | 4 | 1000 | fourth-power prime in (4,7) |
| 4 | 1 | 110000 | fifth-power prime in (4,4,5) |
| 5 | 4 | 2900 | fourth-power prime in (4,5,5) |
| 3 | 1 | 4000 | fourth-power prime in (3,4,6) or seventh-power prime in (3,3,7) |

The following strict lower products each exceed Y. All comparisons
use integers. Primes in a list are distinct, and exponents refer to Y.

| List | Lower product |
|---|---|
| (5,7) | (100 U)⁵ (10 U)⁷ |
| (4,7) | (1000 U)⁴ (1800 U)⁷ |
| (4,4,5) | K⁸ (110000 U)⁵ |
| (4,5,5) | (2900 U)⁴ K¹⁰ |
| (3,3,7) | K⁶ (4000 U)⁷ |
| (3,4,6) | (24 U)³ (4000 U)⁴ K⁶ |

For the last row, if Y = p³ q⁴ r⁶, then p is the squarefree part
and Y = q (p q r²)³. Thus both bounds apply to their respective
primes simultaneously. The greatest integer q with
(24 U)³ q⁴ K⁶ < Y is 3987914153052456386916, below 4000 U.
The comparisons for (5,7) and (4,7) exclude Y = x⁵ y⁷ and Y = x⁴ y⁷
for arbitrary positive bases. Apply each test to its base, absorbing
multiples of the other exponent into w.

We also obtain H(8,3) = 841000 and H(6,5) = 1000000. The first
reproduces the previous eighth-power endpoint with a different CRT
split. The second is ten times the earlier sixth-power bound.
The [cube result](min14_cube127.md) H(3,2) = 127 and the
[earlier fifth-power check](min14_high143.csv) H(5,1) = 6 give

    (841000 U)³ (127 U)⁸ > Y,    (1000000 U)⁵ (6 U)⁶ > Y.

These are the two cross-checks, with no further change to the 70 inputs.

## Local rule and coverage

For a modulus m used by a test, Y is a unit. Choose a such that
ae ≡ 1 modulo d. If Y = z^e w^d then z belongs to Y^a times the
unit d-th powers modulo m. The code forms this set by direct
multiplication, including at prime powers. For each modulus in a CRT
list, the lifts by the previous period visit every residue once by
coprimality. The independent controls check the rule by testing
z^e w^d ≡ Y directly.

The [six direct tests](min14_cosets143.cpp) use two coprime periods
T and C with M = TC above the scan endpoint L. For the moduli in T,
list in increasing order all 0 < v < T passing the tests on C v.
For those in C do the same with 0 < h < C and T h. Since C and T
are units in the opposite rings, every admissible z has exactly
one pair (v,h) in these lists. Its representative is

    z = C v + T h − j M,    j = 0 or 1.

For each j and decreasing v, both endpoints of
j M < C v + T h ≤ j M + L are nondecreasing in the h list.
The two cursors therefore visit precisely the required pairs.
Both periods are below 2^60 and the sum fits in unsigned 128 bits.
The [outputs](min14_cosets143.csv) separate both wraps. The first
two filters after the split are the last two parameters in each
Split in the source. The remaining filters include every other prime
through 599 outside the initial moduli.

The [fourth and fifth power runs](min14_double143.cpp) use the same
intervals. For five moduli, a bit represents a position in the h
list. A row at residue C v modulo p selects positions at which adding
T h − j M passes the local rule. Intersect the five rows, clear
bits beyond both endpoints of the interval, and apply the scalar
tests to the remaining bits. Batches have at most 65536 positions,
with an explicit size check. See [counts](min14_double143.csv).

**Local survivors matter.** Every candidate still present after 599
is tested for exact divisibility of Y using GMP. For example, with
(d,e) = (5,2) the sole survivor is 5671164619773624577 and

    Y mod 5671164619773624577 = 4388792065574413964.

The CSV gives the first such survivor in each nonempty wrap and
the count of actual divisors. No local survivor divides Y. The
[controls](min14_cosets143_test.cpp) also inject hits, test both
wraps, compare the batch masks against scalar enumeration and exercise
the conversion of a candidate above 2^64.

The [cubic run](min14_twocubes.md) uses a different partition. Its
proof and coverage checks are given separately.

## Enumeration and replay

The [checker](min14_cosets143.py) starts from Y < K^16. Small modular
witnesses exclude every common prime exponent divisor through 13.
A powerful Y would therefore have at least two distinct primes, with
a multiset of exponents at least two, total at most 15 and gcd one.
There are 108 such lists. The nine scans on this page plus the three
earlier bounds (2,1), (3,2), (5,1) at 24, 127, 6 in units U give
64 lists directly. The checker compares them to the prior archive,
also enumerating recursively with all retained prime bounds. In the
CSV, status direct, fourth_fifth or cube gives the first decisive
stage. The two-base columns count representations as in the
[prior audit](min14_twobase143.md), allowing common factors.

| Base exponents | 2+3 | 2+5 | 2+7 | 2+9 | 3+4 | 3+5 | 3+7 | 4+5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lists | 64 | 16 | 5 | 1 | 7 | 3 | 1 | 1 |

There is also a short check specifically for the four-full conclusion.
The exponent budget allows at most three primes. After removing
common exponent divisors there are 14 lists with all exponents ≥ 4.
The following are the prime floors in exponent order, with each
integer denoting that multiple of U. Substitution in the product
excludes every row except the first.

| Exponents | Floors |
|---|---|
| (4,5) | 2900, 110000 |
| (4,7) | 1000, 1800 |
| (4,9) | 4000, 110000 |
| (4,11) | K, 1800 |
| (5,6) | 1000000, 6 |
| (5,7) | 100, 10 |
| (5,8) | 110000, K |
| (5,9) | 127, 2900 |
| (6,7) | K, 4000 |
| (7,8) | 1800, K |
| (4,4,5) | K, K, 110000 |
| (4,4,7) | K, K, 1800 |
| (4,5,5) | 2900, K, K |
| (4,5,6) | K, 24, K |

For the uniqueness claim, the nonpower checks give gcd(m,n) = 1
and x,y > 1, so m+n ≤ 15. If n ≥ 4 then mn ≥ 10. Every surviving
exponent is at most 9. Two distinct assignments e = mi + nj would
differ by at least n in i, forcing e ≥ mn. Thus each assignment is
unique. For n ≥ 5 the exponent limit already forces j ≤ 1 and the
weight bound gives Ω(y) ≤ 2. For (m,n) = (3,4), the only lists are
the five without a 2 in the coprime square-cube family above, plus
(3,7) and (3,4,7). The only exponents are 3, 4, 7, realised by
(1,0), (0,1), (1,1). At most two contain a factor from y.
For (3,5) the only possibilities are (3,5), (3,3,5), (3,5,5).
For (3,7) and (4,5) both bases are distinct primes. The checker
enumerates assignments for all pairs, including m = 2. Two shared
primes would need weight at least 2(m+n), which is above 15 except
for (2,5) and (3,4). In those two cases none of the live lists has
two exponents at least 7.

For a full replay reproduce the earlier inputs as described in
[min14_twobase143.md](min14_twobase143.md), including the long factorial
and square-class runs. In experiments on 64-bit Linux with GCC, GMP
and Python 3.11+, run the following commands.

```sh
set -eu
tmp=$(mktemp -d)
for n in min14_cosets143 min14_double143 min14_cosets143_test min14_twocubes min14_twocubes_test; do
  g++ -std=c++17 -O3 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_cosets143_test"
"$tmp/min14_twocubes_test"
"$tmp/min14_cosets143" > "$tmp/plain"
"$tmp/min14_double143" > "$tmp/batch"
OMP_NUM_THREADS=7 "$tmp/min14_twocubes" 1 > "$tmp/cube"
python -S -O min14_cosets143.py "$tmp/plain" "$tmp/batch" "$tmp/cube"
```

The three programs reproduced the split archives byte for byte in
single runs per executable. The fourth-, fifth- and seventh-power tests
checked 415035 local survivors by exact division in total. The Python
checks alone verify archive consistency and implications.
The C++ replays establish the computational inputs. The proof uses
no time limit, forecast, abc hypothesis or claim of Lean verification.
