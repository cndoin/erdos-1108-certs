# A square-divisor test at the exponent 12/5 for d = 143

Let S = 14! + 17! + 24! + 143!, Y = S / 959920164403200 and
F = S / (2¹¹ 3⁵). Write M = c²sY as below. For **every positive x
with x² dividing Y**, set U = (cx)¹² / M⁵. The strict bounds hold
without assuming powerfulness.

| M | c | s | Lower bound for abs(U − 1) | Lower bound for abs((cx)¹² − M⁵) |
|---|---:|---:|---:|---:|
| Y | 1 | 1 | 5.1 × 10⁻²¹ | 10¹¹⁴² |
| F | 5005 | 77 | 2.2 × 10⁻²⁰ | 10¹¹⁸⁹ |
| S | 30030 | 1064448 | 1.7 × 10⁻¹⁷ | 10¹²²¹ |

For a powerful S take x = rad(Y), so cx = rad(M) by the
[small valuations](min14_sum143.md). Put T(M) = rad(M)¹² / M⁵.
The exponent 12/5 is chosen because 1/2 + 1/3 = 5/6. When Y = A²B³
with coprime squarefree bases, T(Y) = A²/B³ exactly.

**One-sided restriction.** If S is powerful and T(S) ≥ 10⁻⁹²,
every prime exponent of Y is 2 or 3. In particular Y has a unique
square times cube assignment, even allowing common factors.
For T(S) in [1/2,2] just **eight lists and 21 prime orders** pass
the comparison below. Both products S = PQ of perfect powers
(square P, cube Q) then have P > 10¹⁶ Q.

These are implications. There is no known lower bound T(S) ≥ 10⁻⁹²
here. The [50-row table](min14_excess143_orders.csv) preserves the
earlier decisions and reports separate restrictions for each band.
The global counts stay at 30 of the original 50 lists in 200 orders,
and 61 lists in 422 orders overall. The case d = 143 remains open.

## A single integer for all square divisors

Put t = Y/x². Then U = M/(st)⁶. The integer t is 3 modulo 8,
and lies in Y times the nonzero squares at each odd prime through
599 because Y is a unit there. This argument needs neither t³
dividing Y nor t squarefree. In particular one must test s = 1064448
for S, distinct from the two cube scales 462 and 1848.

Take g = floor(M^(1/6)/s). The scans rule out g − h < t ≤ g + h.
The [integer checks](min14_excess143.py) compare M with
(1 + ε)(s(g − h))⁶ and (1 − ε)(s(g + h + 1))⁶ for each stated ε.
Monotonicity proves the first table.

| M | h | Through 89 | Through 139 | Through 599 |
|---|---:|---:|---:|---:|
| [Y](min14_balance143.md) | 5 × 10¹⁷ | 3623133488 | 3242354 | 0 |
| [F](min14_sum143.md) | 10¹⁸ | 7246155685 | 6483342 | 0 |
| [S](min14_excess143.csv) | 5 × 10¹⁷ | 3623096280 | 3244821 | 0 |

For S, g = 172663734621046669701407521582251933. The new
[driver](min14_excess143.cpp) uses the same translated sieve as for F.
It runs with 145672800 left classes and again with
[173638080 left classes](min14_excess143_alt.csv). Both runs use
the same source with different CRT partitions and agree at every
reported prime cutoff. The arithmetic of the translated interval
is described in the [full-sum note](min14_sum143.md).

## When a fourth power divides Y

Assume S powerful. For x = rad(Y), t has exponents e − 2 at primes
with exponent e in Y. Its squarefree part is the squarefree part b
of Y. By the [square sieve](min14_order1400.md) and the
[30H factorial](min14_six143.md), b > L = 1400 × 10¹⁸ and all
prime divisors exceed K = 30 × 2⁴⁴. If any e ≥ 4, then t = b z²
with z > K. Hence T(M) < M/(sLK²)⁶, below 10⁻⁷⁰, 10⁻⁷², 10⁻⁹²
respectively for Y, F, S.

Otherwise A and B are the products of the primes of exponent 2
and 3 respectively. Then t = B and each prime has a unique
assignment in Y = A²B³. In the S band the two possible lifts
[from the valuations](min14_sum143.md) have Q = (vB)³ with
v = 462 or 1848. Thus P/Q = T(S)(1064448/v)⁶ > 10¹⁶.

## Order comparison

For each M separately suppose 1/2 ≤ T(M) ≤ 2. Then B³ need not
be small, but B < K³ since 2M < (sK³)⁶. Thus B has at most two
prime factors. For an increasing prime order w, let j count the
threes and n be its total weight. For every nonempty suffix take
the corresponding counts a and weight d. The least and greatest
a/d bound the weighted average

    log(B / Kʲ) / log(Y / Kⁿ).

Indeed writing each prime as K times successive increasing ratios
gives weights d times the logarithms of those ratios. For either
extreme the corresponding endpoint for B is Kʲ (Y/Kⁿ)^(a/d).
The checker compares sixth powers after raising to d. Equality
at an extreme cannot occur since all ratios exceed one and both
exponents occur. Pure powers are excluded by the earlier nonpower
tests. A second enumeration starts from all words in 2 and 3 of
weight at most 15, testing each individual suffix as an endpoint.
It gives the same sets without reading the order table.

| Band | Lists | Orders |
|---|---:|---:|
| Y | 6 | 18 |
| F | 6 | 16 |
| S | 8 | 21 |

## Replay

Reproduce the linked Y and F sweeps and the prior bounds first.
From experiments on 64-bit Linux with GCC, GMP and Python 3.11+ run

    set -eu
    r=$(mktemp -d)
    flags="-O3 -std=c++17 -march=native -fopenmp"
    g++ $flags min14_excess143.cpp -lgmpxx -lgmp -o "$r/one"
    g++ $flags -DSUM143_ALT min14_excess143.cpp -lgmpxx -lgmp -o "$r/two"
    "$r/one" > "$r/default.csv"
    "$r/two" > "$r/alt.csv"
    python3 -SO min14_excess143.py "$r/default.csv" "$r/alt.csv"

Without arguments the checker uses archives only. The sweeps establish
the zero counts. Checking the table alone does not reproduce them.
