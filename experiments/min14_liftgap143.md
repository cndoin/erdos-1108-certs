# Separation of the two bases in the full sum at d = 143

Let S = 14! + 17! + 24! + 143!, D = 959920164403200 and Y = S/D.
For **any** representation S = U² V³ by positive integers,

    |U − V| > 10^32.

The bases may have common factors. There is no assumption on the
radical, the largest prime or the number of primes in either base.
This also covers any product of two nontrivial perfect powers giving S.
Indeed the valuation 2 at 5 forces a square and the valuation 3 at 7
then forces a cube. This result concerns the bases of the full sum.
The [previous gap for x and y](min14_gap143.md) concerns Y = x² y³.

## How the full sum changes the local calculation

The factorization D = 2¹¹ 3⁵ 5² 7³ 11³ 13² and gcd(D,Y) = 1
follow by direct arithmetic. Splitting the valuations as 2i + 3j
gives precisely two choices for U = cx, V = dy with Y = x² y³.
Only 11 at the prime 2 admits two splittings. See also
[the full-sum calculation](min14_sum143.md).

Set W = 2U + 3V and g = gcd(2c,3d). Work with the integer
W/g = (2c/g)x + (3d/g)y. The inputs x and y are units for all
moduli used below, even where U or V is a nonunit.
Define z = floor((3125 S)^(1/5)/g) and h = W/g − z.

| c | d | g | W/g | Tested offsets 1 through N |
|---:|---:|---:|---|---:|
| 3120 | 462 | 6 | 1040x + 231y | 31 × 10¹² |
| 390 | 1848 | 12 | 65x + 462y | 16 × 10¹² |

AM–GM gives W⁵ ≥ 3125 S. The checker verifies (gz)⁵ < 3125 S
so h ≥ 1. With t = U − V the identity

    3125 S = (W+3t)² (W−2t)³
           = W⁵ − 15W³t² + 10W²t³ + 60Wt⁴ − 72t⁵

bounds the offsets from above. Put R = 10³² and a = gz. For |t| ≤ R,

    W² − 3125 S/W³ ≤ R² (15 + 10R/a + 60R²/a² + 72R³/a³).

The left side increases for W > 0. At W = g(z+N) it already
exceeds the right side by exact integer comparison in both rows.
Thus the inclusive ranges in the table suffice.

## Independent counts

Use moduli 8, 27, 5, 7 and every prime from 11 to 599.
Direct reduction shows Y is a unit at each modulus. All solutions
to x² y³ = Y in local units have the parametrization

    x = Y² u³,    y = Y⁻¹ u⁻²,    u = (xy)⁻¹.

For each modulus retain the resulting residues of W/g − z.
The [Python check](min14_liftgap143.py) starts with offsets modulo
8 · 27 · 5 · 7 · 13 · 17 · 19 · 23 = 730122120. A bit at position j
in a row r represents r + 730122120 j, with r from 1 to 730122120.
The [C++ check](min14_liftgap143.cpp) independently enumerates
pairs modulo each modulus. It includes 29 in the initial period,
uses representatives starting at zero and reads each 64-bit block
in descending order. Both produce the [same counts](min14_liftgap143.csv).

| g | After the eight initial moduli | Through 139 | Through 211 | Through 599 |
|---:|---:|---:|---:|---:|
| 6 | 6847731161 | 65495 | 156 | 0 |
| 12 | 14137251438 | 135105 | 291 | 0 |

No tested offset survives. This proves the gap without using the large
factorial computation or any enumeration of exponent lists.

## Consequence for the original 50 lists

Suppose S is powerful. Then Y is powerful and has at least one
representation x² y³ by splitting its prime exponents. Write ρ = rad(Y).
For each of the two rows separately define

    T = (c/d) ρ⁵/Y².

Then **|T − 1| > 3 × 10⁻¹⁸**. To see this, put E = xy/ρ,
a positive integer. We have T = (U/V)/E⁵. If E > 1 then
E > K = 192 · 2⁴⁴ by the [factorial bound](min14_exact143.md).
Also y > L = 1400 · 10¹⁸ by the [square test](min14_order1400.md)
since Y = y(xy)². Consequently T² < 49 Y/(L⁵ K¹⁰) < 10⁻²⁶.
If E = 1, then T = U/V. When T ≥ 999/1000 we have
V⁵ = S/T² < (10⁵⁰/3)⁵, giving the claim by the base gap.
Smaller T already satisfies the claim.

For **9/10 ≤ T ≤ 11/10** the only possible orders, with exponents
written at increasing primes, are as follows.

| c | d | Orders |
|---:|---:|---|
| 3120 | 462 | 23 223 332 2233 2323 2332 3223 3332 23332 32332 33232 33322 |
| 390 | 1848 | 32 223 332 2223 2332 3223 3232 3322 22233 22323 23223 32223 |

Indeed E = 1 forces x and y to be coprime and squarefree, so only
exponents 2 and 3 occur. Both occur by the [non-power tests](min14_live143.md).
If there are A twos and B threes, then 2A + 3B ≤ 14 by the
[weight bound](min14_weight143.md). Write each prime as K times the
product of successive ratios up to that prime, starting at K.
For a suffix with p twos and q threes, the corresponding ratio
contributes with exponents p − q to (x/y)/K^(A−B) and 2p + 3q
to Y/K^(2A+3B). Each ratio exceeds one. Therefore

    log((x/y)/K^(A−B)) / log(Y/K^(2A+3B))

is a weighted average of the suffix values (p−q)/(2p+3q).
Comparing its endpoints with the band by raising positive integers
to powers leaves twelve orders in six lists per row. A second check
uses the vertices for all 307 orders from the previous stage.
The two bands cannot hold simultaneously, since the two T values
differ by a factor of 32. Neither band is assumed globally.
The unconditional counts stay at 27 of the original 50 lists and
52 lists overall. Powerful status at 143 remains open.

## Verification

From experiments with Python 3.11 or later and GMP on 64-bit Linux run

    tmp=$(mktemp -d)
    g++ -O3 -std=c++17 min14_liftgap143.cpp -lgmpxx -lgmp -o "$tmp/check"
    "$tmp/check" > "$tmp/replay.csv"
    python3 -BSO min14_liftgap143.py "$tmp/replay.csv"
    python3 -BSO min14_liftgap143_tests.py

Without a file argument the Python script still recomputes the entire
offset sieve. The [additional tests](min14_liftgap143_tests.py) check
the local images, mask endpoints, polynomial and conditional order sets.
For the separate inputs to the radical consequence follow the prior
[replay instructions](min14_exact143.md#reproduction).
