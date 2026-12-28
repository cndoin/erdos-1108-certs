# Cubic bound for the exponent 1 modulo 3 at d = 143

For the fixed Y of the [main note](min14_cosets143.md) and any
positive integers z,w satisfying Y = z w³, **z > 4000 · 10^18**.
Only mode 1 of the [scanner](min14_twocubes.cpp) supplies evidence
here. The optional second mode is not used. Set L = 4000 · 10^18.

## Counting the candidates once

Use the local rule for unit cubes. Here z belongs to Y times the
unit cubes at each tested modulus. For the CRT part take

    T = 2 · 7 · 9 · 13 · 19 · 31 · 37 · 61 · 67 · 127 · 139
      = 2575455647511474
    C = 43 · 73 · 79 · 97 · 103 · 109
      = 270056020639.

All factors displayed are pairwise coprime. Write

    z = C v + T(h − C),    0 ≤ v < T.

For any integer z there is exactly one such pair with integral h.
Indeed v is fixed by reduction modulo T and then h is determined.
Conversely C v must pass the tests at all factors of T and T h
must pass them at all factors of C. In particular v is odd.

Write s = T/(127 · 139). Start with the 5068800 admissible classes
modulo s by successive CRT lifts. For 0 ≤ j < 127 · 139, take their
translates by js and test the two last primes. This gives exactly
9792921600 valid v in all. Each block has js ≤ v < (j+1)s.
For a = js, b = a+s and 0 < z ≤ L, the following inclusive
bounds on h follow by rounding outwards.

    C − floor(C b/T) ≤ h ≤ C + ceil(L/T) − floor(C a/T).

The h list starts from 9504768 classes modulo C/109. Include every
translate in these bounds and test 109, including translates above
C. Thus the list is strictly increasing and contains every h needed
for the entire block.

## Restricting the bit masks

For fixed v, a bit in the h list is eligible when

    C T < C v + T h ≤ C T + L.

Let x be the last h in a word of 64 entries. Its threshold is
max(0,ceil(T(C−x)/C)). Since v is odd and T even, equality
C v + T x = C T is impossible. All words before the first one with
threshold ≤ v are too small. As v decreases in the block this
starting word can only advance.

The program retains 40 words from that position. For each possible
starting word it explicitly checks that when y is the first entry
just beyond those 40 words, T(y−x) > L. Since x already exceeds the
lower cutoff, y and all later entries exceed the upper cutoff.
Trailing padding bits are zero. If every word is below threshold the
read is entirely padding. Every surviving bit is checked against both
exact endpoints. The products involving C T and z use unsigned
128-bit arithmetic.

The nine mask moduli are 151, 157, 163, 181, 193, 199, 211, 223 and
229. Each mask for a residue of v combines the positions having an
allowed sum of C v and T(h−C) modulo the given prime. Finally check
all remaining primes congruent to 1 modulo 3 through 997. The
[127 output rows](min14_twocubes.csv) partition all 17653 blocks into
half-open intervals of 139. A total of 932629937 candidates passed
through 229 and zero passed the final conditions.

The [independent tests](min14_twocubes_test.cpp) cancel the denominator
in the factorial one factor at a time. They check the unit classes
by Euler's criterion and the two unit cube residues modulo 9. They
verify both initial CRT lists, enumerate whole h windows at the ends
and middle, compare scalar scans and inject hits immediately on and
outside inclusive endpoints.

## Reproduction

See [the replay commands](min14_cosets143.md). The first run used
the optional block arguments 1 0 556 and 1 556 17653, joining the data
rows without a second header. Both cutoffs are multiples of 139.
A single-call mode 1 replay checks the complete row sum in C++ as
well as in Python. The archived rows must agree with this replay.
