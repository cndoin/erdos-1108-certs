# Square and ninth-power bounds for the fixed d = 143 sum

Write Y = (14! + 17! + 24! + 143!)/959920164403200 and U = 10^18.

**There are no positive integers x,y with Y = x² y⁹.** No
coprimality assumption or factorial prime bound is needed for this
part. The new square-class bound also removes (2,4,7) and (2,2,2,7)
using the archived 27th factorial checkpoint. The [64 input lists](min14_cosets143.md)
therefore give [61 open exponent lists](min14_powerpairs143_lists.csv)
in nine canonical families, including **30** in the canonical
square-cube family. This is an unconditional computer-assisted
restriction. The original candidate remains unresolved.

## The two inequalities

* If Y = b t² then b > L = 446 U by the [square scan](min14_square446.csv).
  This includes the squarefree part of Y. A unique odd exponent in an
  exponent list consequently forces its prime to exceed L.
* If Y = x² y⁹ then x > X = 240000 U by the [ninth-power scan](min14_ninthbase143.csv).
  In the same equation Y = y (x y⁴)², so y > L. But X² L⁹ > Y.

In fact the greatest integer y with X² y⁹ < Y is 445918097372911641006.
The greatest integer x with x² L⁹ < Y is 239801734495165083693054.
The product comparison fails at 445 U in place of L.

Let K = 27 · 2^44 = 474989023199232. Every prime in Y exceeds K by
the [archived factorial calculation](min14_frontier143.md). For (2,4,7)
and (2,2,2,7), the seventh-power prime is the squarefree part and
the even exponents have weight six. This gives Y > K⁶ L⁷ > Y.
The largest integer z with K⁶ z⁷ < Y is 445746695857124068897.
The comparison fails if K is reduced to 26 · 2^44 or if L is reduced to
445 U. The ninth-power exclusion and these two exclusions are disjoint.

## Direct proof for the canonical square-cube family

To derive the 30 lists, use **20 · 2^44** for the factorial bound,
the two new scans and three earlier power tests. It does not use any archive
of exponent lists. Let J = 20 · 2^44. Write Y = A² B³ with coprime
positive A,B. Assign even exponents to A first, so the multiplicities
in B are odd. We have Y ≡ 3 modulo 8 and Y^10 modulo 31 is neither
0 nor 1. Thus Y is neither a square nor a cube and both bases exceed one.

Since J^16 > Y, the prime counts with multiplicity satisfy
2Ω(A) + 3Ω(B) ≤ 15. If B is prime then B > L, so J^12 L³ > Y
reduces the cap on Ω(A) to five. The option B = p³ is excluded by
the new ninth-power result. The remaining odd partitions of Ω(B)
give the following table. The A partitions list multiplicities of
primes **in A**.

| Multiplicities in B | Maximum Ω(A) | Omitted A partitions | Left |
|---|---:|---|---:|
| (1) | 5 | (3), (4), (5), (2,3) | 14 |
| (1,1) | 4 | (3), (4) | 9 |
| (1,1,1) | 3 | (3) | 5 |
| (1,1,1,1) | 1 | none | 1 |
| (1,3) | 1 | none | 1 |

Here are all the omissions.

* A = p³ makes Y a cube. If A = p⁴, the equation is Y = B³ p⁸.
  The [eighth-power](min14_cosets143.md) and [cube](min14_cube127.md)
  bounds give B > 841000 U and p > 127 U. Their lower product
  (841000 U)³ (127 U)⁸ exceeds Y.
* A = p⁵ would give Y = p (p³ B)³, hence p > 4000 U by the
  [other cube class](min14_twocubes.md). B is prime by the weight
  cap, so Y > (4000 U)^10 L³ > Y.
* For A = p² q³ the same test applies to p via Y = p (p q² B)³.
  Again B is prime. This requires Y > (4000 U)⁴ J⁶ L³ > Y.

Consequently a nonsquarefree B forces the single list (2,3,9),
with A prime and B = p³ q. Also B > A² since B > J⁴ and J^16 > Y.
Using the stronger 27th factorial checkpoint, the [four-factor
result](min14_cube127.md) additionally gives A larger than both primes in B.

In every one of the 30 cases, **rad(Y) > 10^51**. For each list with
M = max e_i, the checker uses rad(Y)^M = Y ∏ p_i^(M−e_i), with floor J
increased to L for a unique odd exponent. A sole exponent nonzero
modulo 3 raises its prime floor to 4000 U or 127 U according as it is
1 or 2 modulo 3. All comparisons are integer inequalities.

## All two-base power representations, allowing common factors

Suppose Y = x^m y^n for positive integers x,y and 2 ≤ m < n. The
[nonpower checks](min14_cosets143.py) and Y < K^16 imply x,y > 1,
gcd(m,n) = 1 and m+n ≤ 15. This leaves 22 exponent pairs to test
directly. For any earlier or new lower bound H(d,e) on z with
Y = z^e w^d, if d divides n and m ≡ e modulo d, take z = x and
w = x^((m−e)/d) y^(n/d). The rule for y is symmetric. Use the maximum
applicable bound and K on each base. Multiplying the two lower
powers rules out 15 pairs. Exactly seven pass this comparison.

| Pair (m,n) | (2,3) | (2,5) | (2,7) | (3,4) | (3,5) | (3,7) | (4,5) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Compatible open lists | 61 | 13 | 2 | 7 | 3 | 1 | 1 |

In particular **n ≤ 7**, and for (2,7) the only possible lists are
(2,7) and (2,2,7). Here y must be prime and x a prime or a product
of two distinct primes, coprime to y.

There are **at most three** representations of this Y across all
pairs, counting a representation as (m,n,x,y) with m < n. At most
two have coprime bases. Indeed, for the fixed primes of one list,
enumerate all nonnegative solutions of e_i = m a_i + n b_i at each
prime. Their Cartesian product specifies the bases uniquely. Require
a_i b_i = 0 at every prime to count just the coprime ones. The
[table](min14_powerpairs143_lists.csv) repeats a pair once per
representation, using m+n as the pair label. The three exclusions
are marked with the step that removed them.

| Total representations | With coprime bases | Lists |
|---:|---:|---:|
| 1 | 0 | 13 |
| 1 | 1 | 20 |
| 2 | 0 | 2 |
| 2 | 1 | 13 |
| 2 | 2 | 8 |
| 3 | 1 | 4 |
| 3 | 2 | 1 |

Only (2,7), (2,2,7), (2,5,6), (3,7) and (4,5) allow three.
The [second enumeration](min14_powerpairs143_tests.py) checks these
counts by multiplying the local numbers of choices. A powerful Y
would have at least one representation, since every exponent ≥ 2
is a sum of twos and threes. These upper bounds do not prove existence.

## Square scan and independent controls

The [scanner](min14_square446.cpp) tests all 0 < b ≤ L, including
nonsquarefree integers. If Y = b t², then b ≡ 3 modulo 8 and b
lies in Y times the nonzero squares modulo each odd prime through
599. Y is checked to be a unit at each modulus. Split the congruences
through 71 into the coprime periods

    T = 8 · 5 · 13 · 19 · 29 · 37 · 43 · 53 · 61 · 71 = 104637938632760
    C = 3 · 7 · 11 · 17 · 23 · 31 · 41 · 47 · 59 · 67 = 21328433545881.

There is a unique expression b = C v + T (h − C) with 0 ≤ v < T
and h integral. Reduction modulo T fixes v, then b fixes h.
Test C v for the moduli of T and T h for the moduli of C.
Successive CRT lifts give 14859936 initial v classes modulo T/(61·71)
and 9108000 h classes modulo C/(59·67). Each lift visits every residue
of the next modulus once. The two final primes on each side are
tested on the translates, including h above C. There are 15602932800
admissible v in total. The 71 output rows partition 61·71 translates
into half-open blocks of 61 translates, subdividing each translate
into 128 intervals.

On a subinterval a ≤ v < b' every required h lies between
C − floor(C b'/T) and C + ceil(L/T) − floor(C a/T), inclusive.
Keep this sorted h list. In each word of 64 entries let x be its
last h. The first word whose last entry has C v + T x ≥ CT can only
advance as v decreases. Equality is impossible since v is odd and
T is even. Beginning there, read 32 words. If the first h beyond
them satisfies T(h−x) ≤ L, read another 32. For each starting word
the code verifies that any h beyond the 64 words satisfies T(h−x) > L.
Out-of-range bits are zero. A starting position past all real words
reads only padding.

For each prime from 73 through 139, the mask for v modulo that prime
selects the positions with admissible C v + T(h−C). Intersect all 14
masks, check both endpoints by exact unsigned 128-bit arithmetic and
test the remaining primes through 599. The optional AVX-512 byte lookup
and portable scalar code implement the same mask. The [controls](min14_square446_test.cpp)
verify the local rules by Euler's criterion, CRT completeness, every
mask bit on three subintervals, 387 sampled rows and synthetic hits,
including the second read, 0, 1, U, U+1, L−1, L and L+1.

The [interval table](min14_square446_bins.csv) counts candidates
after 139 for each (i U,(i+1) U]. The complete run had **1445642501**
candidates through 139 and **zero** through 599. The sum over the 71
blocks equals the sum over all 446 intervals. All 24 previously covered
intervals agree separately, including the [first](min14_joint.md).
The two indices in the earlier paired scan give identical rules through
139. The total over these 24 intervals is 77808230. The portable and
AVX-512 builds also agreed on all 446 bin counts for each of the
three complete translates below, run separately.

| Translate (zero based) | Eligible v | Through 139 |
|---:|---:|---:|
| 0 | 3602816 | 333716 |
| 2165 | 3602818 | 332765 |
| 4330 | 3602157 | 334291 |

## Ninth-power scan

For Y = x² y⁹, x belongs to Y⁵ times the unit ninth powers at every
tested modulus since 2 · 5 ≡ 1 modulo 9. The [scanner](min14_ninthbase143.cpp)
uses the [two-list CRT sweep](min14_cosets143.md) with initial moduli

    2, 19, 37, 127, 163, 181, 271, 379
    7, 13, 27, 73, 109, 199, 307, 397.

The lists have 50803200 and 50552832 entries. Summing over the two
wraps, 2402427902 candidates lie in range, 266290997 pass 433,
29530018 also pass 487 and none pass all tests through 599.
The [alternate split](min14_ninthbase143_test.cpp) exchanges 19 and 27,
checks the unit rules by direct substitution and reproduces the same
totals. The search includes both endpoints 1 and X.

## Replay

First reproduce the [earlier bounds](min14_cosets143.md) for the
full classification. In experiments on 64-bit Linux with GCC, GMP
and Python 3.11+, run the following commands.

```sh
set -eu
tmp=$(mktemp -d)
for n in min14_square446 min14_square446_test min14_ninthbase143 min14_ninthbase143_test; do
  g++ -O3 -std=c++17 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_square446_test"
"$tmp/min14_ninthbase143_test"
"$tmp/min14_ninthbase143" > "$tmp/ninth"
OMP_NUM_THREADS=8 "$tmp/min14_square446" > "$tmp/blocks" 2> "$tmp/bins"
python -S -O min14_powerpairs143.py "$tmp/blocks" "$tmp/bins" "$tmp/ninth"
python -S -O min14_powerpairs143_tests.py
```

The square run also used -mprefer-vector-width=512. To check the
sample translates, compile min14_square446.cpp a second time without
-march=native or other architecture flags on x86-64, then compare
both output streams of the two builds with arguments `0 1`,
`2165 2166` and `4330 4331` respectively. Running the
[checker](min14_powerpairs143.py) without C++ files validates archive
consistency and integer consequences only. Establishing coverage
requires the C++ runs. No forecast or timeout enters a bound.
