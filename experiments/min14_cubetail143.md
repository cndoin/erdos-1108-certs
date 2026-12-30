# Excluding the (3,7) list and order 433 at d = 143

Put S = 14! + 17! + 24! + 143!, Y = S / 959920164403200 and U = 10¹⁸.
For positive integers z and u we have

    Y = z u³  implies  z > 182126 U.

The [previous scan](min14_twocubes.md) covers z ≤ 4000 U. The
[completed extension](min14_cubetail143_prefix.csv) covers
4000 U < z ≤ 182126 U, including the upper endpoint.
No coprimality of z and u is needed. In particular:

* **There are no positive integers a,b with Y = a³ b⁷.**
  Otherwise Y = b(ab²)³ gives b > 182126 U, while the
  [seventh-power scan](min14_radical143.md) gives a > 183000 U.
  But (183000 U)³ (182126 U)⁷ > Y. This excludes every such
  representation, including ones with a common factor.
* For every Y = a³ b⁴ we have **a < b²**. Indeed Y = b(ab)³
  gives b > 182126 U and Y < (182126 U)¹⁰ < b¹⁰. In particular
  Y = p⁴ q³ r³ with primes p < q < r is impossible. Taking b = p
  and a = qr contradicts the inequality. Thus **433** drops out
  of the canonical (3,3,4) list. Orders 334 and 343 remain.

These arguments do not decide whether S is powerful.

## Global counts

Digits in a word give exponents in increasing prime order. For a
powerful Y the [30H prime bound](min14_six143.md) gives total
weight at most 15. The [nonpower tests](min14_cosets143.md)
exclude words with a common exponent divisor greater than one.
The tests for prime floors from [the earlier enumeration](min14_order1400.md)
apply with just one new floor. When all exponents except one are
multiples of three and the exception is 1 modulo three, its prime
takes the role of z. It must exceed 182126 U.

The [new table](min14_cubetail143_orders.csv) compares all 81 rows
of the previous audit, including the 50 historical canonical rows.
The two orders removed are 433 and 73. The latter was the last
order of (3,7), outside the canonical square-cube family.

| Scope | Lists before | Lists after | Orders before | Orders after |
|---|---:|---:|---:|---:|
| Original 50 | 30 | 30 | 200 | 199 |
| All | 61 | 60 | 422 | 420 |

The [checker](min14_cubetail143_final.py) independently regenerates
words of weight at most 15. For a prime with exponent e it tests
each earlier floor rule (m,r) when e is r modulo m and m divides
the gcd of the other exponents. It takes running maxima of the
floors, dividing a budget of Y−1 by each such floor raised to e.
It compares the surviving words against the result of filtering
the old orders directly. Eight canonical families remain, obtained
by grouping each exponent by its least prime divisor.

The power_pairs column allows shared primes. For Y = x^m y^n with
2 ≤ m < n, x,y > 1 we need m+n ≤ 15 and every exponent must be
a nonnegative combination of m,n. Since Y is not a perfect power,
neither base can be omitted. Counting lists for each pair gives

| Pair | (2,3) | (2,5) | (2,7) | (3,4) | (3,5) | (4,5) |
|---|---:|---:|---:|---:|---:|---:|
| Lists | 60 | 13 | 2 | 6 | 3 | 1 |

## Scan record

All 17653 blocks were completed. There were 76277956608 admissible
left classes, 13786477755 candidates through 241 and **zero through
997**. The historical prefix filename now contains the whole table.
The SHA-256 digest of the sorted LF-terminated CSV including its
header is

    5e09a9b01b2017097c91adf149ad3c61696a4a02fcd5380409466cf189b19596

The checker verifies the archived 4096, 5120 and 12288 block prefixes.
The recovered 5120 rows match the [digest saved after disconnection](https://github.com/cndoin/erdos-1108-certs/commit/4638c590650c61e6b13594a3c713b956a33e8787).
The actual rows, not the digest alone, were used in the completed scan.

## Partition and exact endpoints


Use the existing local classes for exponent one. At 9 and at each
prime congruent to 1 modulo 3 through 997, z is Y times a unit cube.
In addition z is odd. Use two coprime moduli

    T = 2 · 7 · 9 · 13 · 19 · 43 · 73 · 103 · 109 · 127 · 139
      = 19361591722862298
    C = 31 · 37 · 61 · 67 · 79 · 97 · 151 · 157
      = 851615350125649.

Write z = C v + T(h − C), with 0 ≤ v < T. This determines v uniquely
as the least residue of z times the inverse of C modulo T. Let
s = T/(127 · 139) = 1096787612466. Block j is the half-open range
js ≤ v < (j+1)s. The [scanner](min14_cubetail143.cpp) lifts 39481344
classes modulo s, testing 127 and 139 after translating by js.
Across all blocks this gives 76277956608 admissible v. The right
list starts with 43929600 classes modulo C/(151 · 157) and tests
both remaining moduli after translation. It need not stop at C.

For bound B put f(v,B) = floor((C(T−v)+B)/T). For endpoints L,H
of the target interval the exact range is f(v,L) < h ≤ f(v,H).
In each batch v decreases. Both cutoffs therefore increase, so
the first lower and last upper cutoff enclose all h needed for
the batch. The two moving indices implement the exact inequalities.
All products involving CT or the interval endpoints use 128 bits.

The mask moduli are 163, 181, 193, 199, 211, 223, 229 and 241.
At modulus p the bit for h in row v mod p checks Cv + T(h−C)
modulo p. On AVX512VBMI the lookup uses the low seven bits for
each half of a 256-byte table, with the high bit selecting the
half for the sign bit of the output. The other build sets each
bit directly. The interval masks discard padding. Every survivor
is checked against both exact endpoints and all remaining tests
through 997 (241 is repeated).

## Verification

The [C++ control](min14_cubetail143_test.cpp) rebuilds Y, checks
the local sets by powering, and checks sortedness, counts and
membership of both CRT lists. For every block it computes the
population by summing frequencies modulo 17653 against translated
allowed residues. It checks each supplied row against the resulting
population. At 15 sample positions it enumerates all h directly,
checks every usable mask bit and repeats the survivor test. These
controls do not replace running the sieve.

On 64-bit Linux with GCC, GMP and Python 3.11+, from experiments,
after reproducing the earlier cubic and seventh-power scans:

    set -eu
    r=$(mktemp -d)
    flags="-O3 -march=native -std=c++17"
    g++ $flags -fopenmp min14_cubetail143.cpp -lgmpxx -lgmp -o "$r/run"
    g++ $flags min14_cubetail143_test.cpp -lgmpxx -lgmp -o "$r/check"
    g++ $flags -DCUBETAIL_SCALAR min14_cubetail143_test.cpp -lgmpxx -lgmp -o "$r/scalar"

    "$r/run" 0 17653 > "$r/prefix"
    "$r/check" "$r/prefix"
    "$r/scalar" "$r/prefix"
    python3 -SO min14_cubetail143_final.py "$r/prefix"

The scanner takes half-open block ranges. The new interval was
computed in batches. After a disconnect we kept complete rows,
filled missing block numbers and sorted by block. The two controls
use the same local data and different mask implementations on
AVX512VBMI hardware. They validate samples and populations, not
two complete independent sweeps.

For a split replay give the same list of batch files to each
control and to min14_cubetail143_final.py. Use a separate CSV with
header per nonoverlapping batch. Input order is immaterial. The
checker compares by block number and rejects duplicates, omissions
and any mismatch with the complete archive. Without arguments it
checks archives and inequalities only. The C++ sweeps establish
the interval exclusions.
