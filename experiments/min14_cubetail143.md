# Extending the cubic sieve for 143

Use Y = (14! + 17! + 24! + 143!) / 959920164403200. For every
Y = z u³ in positive integers the [previous scan](min14_twocubes.md)
gives z > 4000 · 10¹⁸. Here we test

    4000 · 10¹⁸ < z ≤ 182126 · 10¹⁸.

## Verified partial result

The [sorted archive](min14_cubetail143_prefix.csv) contains the first
4096 of 17653 blocks, with 17698648150 valid left classes,
3198865636 survivors through 241 and **zero through 997**. For any
such z within the stated interval the least residue of z/C modulo T
must be at least 4492442060660736. Here division means multiplication
by the modular inverse. The definition of T and C is below.

This restriction is on the CRT coordinate, not an increased lower
bound for z. It applies to both targets below. Both orders remain
open. The global counts are still 61 lists in 422 orders, including
30 of the original 50 lists in 200 orders. No direct exclusion of
143 is claimed.

### Recovery check for the next batch

On 2026-12-30 both controls reported that the first 5120 rows
passed before the execution environment disconnected. The sorted
CSV with the header and LF endings had SHA-256

    375e6b4ec6599fe1bda020998535706e09f28005e373d41207a63e4b5424bdcb

The reported column sums were 22123321131, 3998556047 and 0.
This digest is for recovery only. The additional 1024 rows are
not included in the bound above. If the raw files are available,
retain complete lines, sort by numeric block number and compare
the first 4096 rows with the archive. Check the digest and run
both controls and the Python prefix check on the recovered file.
If missing, replay blocks [4096,5120) and concatenate the data
rows to the archive before sorting. A digest alone cannot certify
the scan.

## Two targets

Exponents in a word are in order of increasing prime.

* In **433**, write Y = p⁴ q³ r³ = p(pqr)³ with p < q < r.
  Then p¹⁰ < Y < (182126 · 10¹⁸)¹⁰. A complete negative scan would exclude
  this one order of the canonical list (3,3,4), leaving 334 and 343.
* In **73**, Y = p⁷ q³ = p(p²q)³. The
  [seventh-power bound](min14_radical143.md) gives q > 183000 · 10¹⁸,
  hence p ≤ 181752640278388709727486. This is the last order of
  (3,7), outside the canonical family.

Both have z = p. The conclusions about these targets require the
entire range, even though 73 has a slightly smaller upper bound.
The other five orders with just one exponent nonzero modulo three
and of residue one are 34, 43, 334, 343, 3334. In each of them
the same test applies to the prime of exponent four when it is
at most 182126 · 10¹⁸.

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

    "$r/run" 0 4096 > "$r/prefix"
    "$r/check" "$r/prefix"
    "$r/scalar" "$r/prefix"
    python3 -SO min14_cubetail143.py --prefix "$r/prefix"

The scanner takes half-open block ranges. The new interval was
computed in batches. After a disconnect we kept complete rows,
filled missing block numbers and sorted by block. The two controls
use the same local data and different mask implementations on
AVX512VBMI hardware. They validate samples and populations, not
two complete independent sweeps.

To extend this archive, begin at block 4096. Keep each batch in a
separate file. Supply the archive and all further contiguous batches
to the controls and to the [Python checker](min14_cubetail143.py)
with --prefix. The checker rejects duplicate or missing blocks,
nonzero hits and differences from the archived rows. Without
--prefix it requires all 17653 blocks before testing the stronger
bound against the previous orders. Archive checks alone do not
establish the computational exclusions.
