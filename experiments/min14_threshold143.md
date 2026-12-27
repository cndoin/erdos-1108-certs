# Ordered prime bounds for d = 143

This page records the earlier 13H stage. The [recovered output and
new scans](min14_frontier143.md) supersede its checkpoint status.

Put Y = (14! + 17! + 24! + 143!)/959920164403200. The [106 lists](min14_factorial143_patterns.csv)
and [11 coprime types](min14_groups143.md) were open at this stage. This note
gives stronger necessary conditions on 32 lists, 17 of them in the
50-list family Y = A² B³. No abc assumption or Lean proof is involved.

## Verified range and replay status

* The squarefree part b of Y exceeds L = 21 · 10^18. The earlier
  [square-class test](min14_factorial143.md) covered 1 through
  7 · 10^18. Each of the [14 additional intervals](min14_ninth143.csv)
  (i · 10^18, (i+1) · 10^18] had zero hits. Their counts through 89
  and 139 sum to 50723078465 and 45385993 respectively. For every odd
  prime tested, Y/b being a square forces b to lie in Y times the
  nonzero squares. Also b is 3 modulo 8. The test covers the union for
  142 and 143, so zero hits suffices.
* Let H = 2^44 and K = 13H = 228698418577408. The [extended run](min14_factorial143.cpp)
  reached K with gcd(K!,Y) = 1. The original four large rows matched,
  and the inverse checks passed through the thirteenth large row.
  This proves that all prime factors of Y exceed K by the same
  [factorial argument](min14_factorial143.md). The execution environment
  disconnected during the longer run. The additional residue rows
  were not archived before disconnection. Recompute the prefix below
  to verify this bound. The original archived table stops at 4H.
  No higher checkpoint is claimed here.
* A separate two-hour PARI factorization attempt timed out. This has
  no bearing on the proof.

The square test translates each residue in [0,T) by the largest multiple
of T at most the lower endpoint, T = 29682952539240. The 528 words
cover 64 · 528 · T > 10^18 + T. The scan discards padding on both sides.
Local offsets fit in 64 bits. The shifted representatives, interval
bounds and candidates use unsigned 128-bit arithmetic. The [mask controls](min14_pair_mask_check.cpp)
check all masks, lift sets and final filters, as well as the translated
endpoints of all 21 intervals against GMP.

## An inequality for several primes at once

For a list with exactly one odd exponent z, its prime is b. Reserve
that prime, using b > L. Otherwise reserve nothing and put z = 0.
Let m be the total weight (sum of exponents) of the remaining primes,
called active in the [table](min14_threshold143.csv). Write them in
increasing prime order as p₁, p₂, … . Their exponents are unknown
in this order. For each j let w be the sum of the largest j−1 active
exponents, including multiplicity in the list.

The first j−1 primes carry total weight h ≤ w. All later primes are at
least pⱼ. As K < pⱼ this gives

    Y ≥ L^z K^h pⱼ^(m−h) ≥ L^z K^w pⱼ^(m−w).

The first inequality is strict when a prime is reserved or j>1.
For j=1 without a reservation it is strict because the lists have at
least two distinct primes. Thus the inclusive upper bound is the largest
integer t with L^z K^w t^(m−w) ≤ Y−1. We use exact integer roots.
An [independent check](min14_threshold143_tests.cjs) enumerates every
subset of j−1 exponent positions and verifies both sides of the cutoff.

| m | z | Lists | Maximum possible smallest active prime |
|---:|---:|---:|---:|
| 16 | 0 | 22 | 344931135449387 |
| 12 | 3 | 9 | 357345546264484 |
| 4 | 9 | 1 | 474172298933817 |

These 32 lists require at least one prime in (K,474172298933817].
Of them, 31 require at least two distinct primes below 10^15, 21
require at least three, eight require four or more and two require
at least five. The sole exception to the two-prime bound is (2,3,10).
For (2,2,9) the second squared prime is at most 983126033292093.

## A necessary cube divisor for 30 lists

Here is a complementary test which uses the exponents of the small
primes. In **30 of the 32 lists**, including 15 from the square and
cube family, a solution requires

    p³ dividing Y for some prime K < p ≤ 872446486552557.

The two exceptions to this deduction are (2,2,9) and (2,2,2,2,2,2,3).
In them all active primes are squared. No claim is made that Y lacks
a cube divisor in the displayed interval.

To prove this, let g be the sum of the active exponents at least 3.
If g is positive, let p be the smallest prime with such an exponent.
All active squares have primes above K, giving

    Y ≥ L^z K^(m−g) p^g.

For m=16 the active exponents cannot consist of squares and just one
cube, by parity. They cannot all be even since Y is not a square.
Thus at least two odd exponents occur and g≥6. For m=12 the active
exponents are all even, so g≥4 if nonzero. At m=4 the sole list in
the table has g=0. With T = 872446486552557 the two comparisons

    K^10 (T+1)^6 > Y,        L³ K^8 (T+1)^4 > Y

rule out p≥T+1 in both cases, since T+1 > K. The second comparison
fails with T in place of T+1, for example in (2,2,2,2,3,4).

More generally let r be the total weight on active primes at least
10^15. Then L^z K^(m−r) (10^15)^r < Y. For m=16,12,4 this gives
r≤4,2,0 respectively, using evenness for m=12. In particular for m=12
only one active prime can reach 10^15 and it must be squared if it
does. The tests check every assignment of exponents to both ranges.

## Interpreting this for the largest family

By the canonical [base assignment](min14_groups143.md), write B = U V³
with U,V squarefree and A,U,V pairwise coprime. Then

    Y = A² U³ V⁹,    b = UV,
    2Ω(A) + 3ω(U) + 9ω(V) ≤ 16.

Here Ω counts prime factors with multiplicity and ω counts distinct
primes. Seven of the 50 lists have total weight 16. Nine more have
U prime, V=1 and Ω(A)=6, hence Y > K^12 L³. The last of the 17 has
U=1, V prime and two squared primes. This requires Y > K^4 L⁹.

The following are **implications only**. Each row after the first needs
a further verified factorial coprimality result. The [integer audit](min14_threshold143.cjs)
computes the consequences using the 106 prior lists.

| If every prime exceeds | All lists left by this comparison | Square and cube lists left |
|:---|---:|---:|
| 13H (checked prefix) | 106 | 50 |
| 20H | 84 | 43 |
| 21H | 75 | 34 |
| 27H | 74 | 33 |

At 20H the type (2,3,11) would disappear. At 27H the upper bound on V
in (2,2,9) would be 20983944041803268458, less than L. The case (2,3)
itself survives all these comparisons.

## Replay

First reproduce the [previous calculation](min14_factorial143.md).
In experiments use 64-bit Linux, GCC, GMP with 64-bit limbs, Python
3.11+ and Node.js with BigInt support. The C++ runs can take hours.
The long mode requests all 27 large rows. The first 24 lines contain
the header, ten small controls and 13 large rows. A successful Python
check alone cannot certify the factorial arithmetic or zero-hit scan.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=6
for n in min14_factorial143 min14_pair_square18 min14_pair_mask_check; do
  g++ -std=c++17 -O3 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_pair_mask_check"
"$tmp/min14_pair_square18" --ninth > "$tmp/ninth"
diff -u min14_ninth143.csv "$tmp/ninth"
"$tmp/min14_factorial143" --test
"$tmp/min14_factorial143" --long > "$tmp/run"
head -15 "$tmp/run" | diff -u min14_factorial143.csv -
head -24 "$tmp/run" > "$tmp/prefix"
python -S -O - "$tmp/prefix" <<'PY'
from pathlib import Path
from sys import argv
from min14_factorial143 import BLOCK, SMALL, verify_rows
print(verify_rows(Path(argv[1]), SMALL+tuple(j*BLOCK for j in range(1,14))))
PY
node min14_threshold143.cjs > "$tmp/audit"
diff -u min14_threshold143.csv "$tmp/audit"
node min14_threshold143_tests.cjs
```
