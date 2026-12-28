# A gap in the canonical square-cube family at d = 143

Use the fixed integer Y = (14! + 17! + 24! + 143!)/959920164403200.
Set U = 10^18, K = 27 · 2^44, L = 446 U and Z = 6500 U.

The [mode 2 scan](min14_cube6500.csv) gives **z > Z whenever Y = z² u³**
with positive integers z,u, even with common factors. The previous bound
was 127 U. This increases the individual prime bounds in nine lists,
seven of them canonical. There are still 61 open lists. The calculation
does not establish whether this Y is powerful.

## A comparison using the squarefree part

Consider the 30 remaining lists in the canonical family Y = A² B³.
Here A and B are coprime and the multiplicities in B are odd. For a
different, unique normalization let b be the product of primes with odd
exponent in Y. Put Y = a² b³ and C = rad(Y)/b. Thus C contains exactly
the primes of even exponent. The bases a,b may share a prime.

| Condition | Number of lists | Exponents |
| --- | ---: | --- |
| 4a < C² | 23 | maximum ≤ 6 with a 2 |
| a = C² | 5 | only 3 and 4 |
| a > 539 C² | 2 | (2,3,8), (2,3,9) |

In particular, the normalized ratio a/C² cannot lie between 1/4 and
539 except at 1. Since rad(Y)^4 / (Y b) = (C²/a)², in 28 cases
rad(Y)^4 ≥ Y b > Y L. In all 30 cases the
[prime bounds](min14_cube6500_lists.csv) give

    rad(Y)^9 > Y Z^7 K^6,
    rad(Y) > 39347087353169811488472052229751214538876236345353382.

For the last comparison the checker takes M = max e_i and uses
rad(Y)^M > V = Y ∏ h_i^(M−e_i), with strict prime bounds h_i.
It verifies V^9 ≥ (Y Z^7 K^6)^M separately for each list.

### Proof of the gap

For maximum exponent at most 4, a/C² is the reciprocal of the product
P of the primes of exponent 2. Thus either P = 1 or P > K.

With a 6, the three remaining lists are (2,3,6), (2,2,3,6), (2,3,3,6).
Write Y = P² b³ r⁶, where r has exponent 6. Absorbing r⁶ into the cube
gives P > Z. The [squarefree bound](min14_powerpairs143.md) gives b > L.
Now

    (P/r)^6 = P^8 b³ / Y > Z^8 L³ / Y > 4^6.

Consequently a/C² = r/P < 1/4. With the former 127 U in place of Z,
the right hand lower bound was less than 1.

For the two largest exponents write Y = p² q³ r^m. If m = 8 then
b = q > L, a/C² = r²/p and

    (a/C²)² Y = q³ r^12 > L³ K^12 > 539² Y.

If m = 9 then B = q r³, b = qr and a = p r³. Hence
(a/C²)² Y = q³ r^15 > K^18, giving a/C² > 6141761902043643.
Also Y/rad(Y)^4 = q² r^14 / Y > K^16 / Y > 167 in this last case.

## Revisiting the original 50 lists

The [50-row table](min14_cube6500_lists.csv) records a short derivation
with the current bounds. The decision is the first sufficient test in
the order below. Historical checkpoint order is recorded separately in
[the factorial frontier](min14_frontier143.csv).

| Applied test | Original cohort remaining | From the weight bound alone |
| --- | ---: | ---: |
| All primes > K, total weight ≤ 15 | 43 | 48 |
| Squarefree part > L | 33 | 35 |
| Y = z² u³ implies z > Z | 32 | 33 |
| Y = z u³ implies z > 4000 U | 31 | 31 |
| Y = z² u⁹ implies z > 240000 U | 30 | 30 |

The last column starts afresh from partitions of weight at most 15
with parts at least 2, gcd 1 and each odd part divisible by 3.
The [nonpower checks](min14_cosets143.py) justify gcd 1. This enumeration
includes five cases already excluded before the historical 50. When
exactly one exponent is nonzero modulo d and its residue is e, the
prime at that position plays the role of z in Y = z^e u^d. Multiply
the strict prime bounds to their listed powers and compare with Y.

In particular, the eighth-power class scan is unnecessary for this
derivation. In (3,8) the prime of exponent 8 exceeds Z and the prime
of exponent 3 exceeds L, contradicting Z^8 L³ > Y. In (3,3,8), use
Z^8 K^6 > Y. The [other cubic bound](min14_twocubes.md) removes (3,4,6)
and (3,10). The [ninth-power test](min14_powerpairs143.md) removes (2,9).
The [independent enumeration](min14_cube6500_tests.py) starts instead
from prime multiplicities inside A and B.

## The largest prime of Y

Across all 61 lists, if r has exponent 6, 8 or 9 then **some other
prime of Y exceeds 4r**. Thus the largest prime of a powerful Y can
only have exponent 2, 3, 4, 5 or 7. In the canonical family it can
only have exponent 2, 3 or 4.

| List | Factor c such that another prime exceeds c r |
| --- | ---: |
| (2,3,6) | 4 |
| (2,2,3,6) | 97 |
| (2,3,3,6) | 98464 |
| (2,5,6) | 9595 |
| (2,3,8) | 969 |
| (2,3,9) | 510032 |

These are all occurrences of those exponents. Let e be the exponent
of r. Among the other primes take the largest strict floor H and put
D equal to the product of their floors raised to the respective
exponents. Then Y > D r^e. In each row the checker verifies
D H^e > c^e Y, giving H > c r. The first row uses Z^8 L³ > 4^6 Y,
which also controls the gap above.

## Four prime factors in the cube base

Count prime factors with multiplicity. The checker tries all allocations
2i + 3j = e separately at each prime in all 61 lists. There are 67
assignments Y = z² u³ and Ω(u) ≤ 4. At equality only (2,3,9),
(2,3,3,6) and (2,3,3,3,3) occur, with z prime and coprime to u.
For each prime r dividing u,

    Y > Z² K^9 r³,     (z/r)³ > Z^5 K^9 / Y > 708³.

Thus z > 708 r and r ≤ 9174445637103055909. If r³ divides u,
then Y > Z² K³ r^9 and r ≤ 12744290412359164.
The scope of this separation is Ω(u) = 4.

## Scan and replay

Mode 2 of the [scanner](min14_twocubes.cpp) uses the same CRT lists of
moduli and signed intervals as [mode 1](min14_twocubes.md). The classes
change. At each tested modulus z must belong to Y² times the unit
cubes, since z = Y²/(z u²)³. Equivalently Y z is a cube. In addition
z is odd. The cutoff is now Z. The scanner retains 56 words per row
and checks at runtime that every omitted position after those words
exceeds the cutoff. The 127 groups cover all 17653 blocks, with
9792921600 left classes, 1515515507 candidates through 229 and
zero candidates through 997.

The [controls](min14_twocubes_test.cpp) check both modes, the initial
CRT lists, ten complete sample windows for h, scalar comparisons on
selected rows and injected endpoints. Given both CSV files they also
recompute all 254 group sizes. Count the initial left classes x by
residue modulo 127 · 139. For each block j and permissible remainder v,
look up x ≡ v − j T/(127 · 139) modulo 127 · 139, with T as in mode 1.

Run from experiments on 64-bit Linux with GMP and OpenMP.

```sh
flags="-O3 -std=c++17 -march=native -fopenmp"
g++ $flags min14_twocubes.cpp -lgmpxx -lgmp -o cube
g++ $flags min14_twocubes_test.cpp -lgmpxx -lgmp -o checkcube
OMP_NUM_THREADS=8 ./cube 2 > mode2.csv
./checkcube min14_twocubes.csv mode2.csv
python3 min14_cube6500.py mode2.csv
python3 min14_cube6500_tests.py
```

The Python checker without arguments checks the archives and integer
consequences. Verifying the scans themselves requires the C++ replays.
See the [factorial record](min14_frontier143.md) for the 4H prefix,
20H and 21H digests and completed 27H run, and the
[preceding audit](min14_radical143.md) for the other families.
