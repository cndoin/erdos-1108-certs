# The cube base in a product of a cube and a fifth power at d = 143

Write Y = (14! + 17! + 24! + 143!)/959920164403200 and U = 10¹⁸.
For positive integers a and b we obtain

    Y = a³ b⁵  implies  a > A = 24 U.

No coprimality hypothesis is needed. If b is composite then **a is the
largest prime dividing Y**. In that case b is the product of two distinct
primes smaller than a, yet b > 192636 a.

## Two order exclusions

The [preceding table](min14_fourcube143_orders.csv) has just three lists
allowing the power pair 3+5. They are 35, 335 and 355, also the only
remaining lists with all exponents odd. Thus a and b must be squarefree
and coprime. For composite b the only possibility is Y = a³ (pq)⁵ with
p < q prime and a a third prime. Use the [factorial bound](min14_exact143.md)
K = 192 · 2⁴⁴ on each prime divisor of Y.

* Order 355 means a < p < q. Already the [earlier test](min14_extra143.csv)
  with exponents 5 and 3 gives a > U and U¹³ > Y. This bound was absent
  from the preceding order calculation. The new sweep covers it again.
* Order 535 means p < a < q. This would give K⁵ a⁸ < Y, whereas

      floor((Y/K⁵)^(1/8)) = 23446425779168071605 < A.

Only 553 remains. In fact q⁵ < Y/(A³ K⁵) gives q ≤ 23120429137760269165,
so a > 1.038 q. Also a³ < Y/K¹⁰ gives a ≤ 59224671853392711350134206
and b > K² > 192636 a.

Thus there are five orders with all exponents odd, namely 35, 53,
335, 353 and 553. The [new table](min14_odd143_orders.csv) leaves 49
lists with 299 orders overall. Neither change affects the original 50
coprime square-cube lists, of which 24 with 152 orders remain.
Powerfulness at d = 143 remains open.

## Local test

At each prime through 599 and at 25, Y is a unit. The congruence
Y = a³ b⁵ requires a to be Y² times a unit fifth power, since
Y² = a (ab²)⁵. Conversely a = Y² t⁵ gives Y/a³ = (Y⁻¹ t⁻³)⁵.
The [checker](min14_odd143.py) also computes the allowed residues
from the original equation.

Let T and C be the products of the two rows below, respectively.

    2  25  41  151  191  211  241
    11  31  61  71  3  101  131  181

They are coprime and TC > A. For 0 < a ≤ A there are unique residues
0 ≤ v < T and 0 ≤ h < C with a congruent to Cv + Th modulo TC.
Enumerate the allowed v and h independently using their local tests.
The [batch run](min14_odd143_batch.csv) keeps 0 < Cv + Th − jTC ≤ A
for j = 0, 1 and repeats the calculation exchanging sides. The
[scalar run](min14_odd143_scalar.csv) uses a = Th − Cv and extends
the h list by one period where necessary. It checks local membership
by direct substitution and uses a separate modular factorial recurrence.
Both use the same CRT class builder. Their totals agree.

| Stage | Count per sweep |
| --- | ---: |
| CRT pairs in the interval | 4,176,162,698 |
| After 251, 271, 281, 311 and 331 | 1,312,797 |
| After all local tests through 599 | 0 |

## Replay

From experiments on 64-bit Linux with Python 3.11+, GCC and GMP run

    set -eu
    tmp=$(mktemp -d)
    python3 -BSO min14_odd143_build.py "$tmp/src"
    for name in batch scalar
    do
        g++ -std=c++17 -O3 -march=native -fopenmp "$tmp/src/$name.cpp" -lgmpxx -lgmp -o "$tmp/$name"
        OMP_NUM_THREADS=3 "$tmp/$name" > "$tmp/$name.csv"
    done
    python3 -BSO min14_odd143.py "$tmp/batch.csv" "$tmp/scalar.csv"
    python3 -BSO min14_odd143_tests.py

The [builder](min14_odd143_build.py) pins the four source digests.
Without paths the checker verifies archived outputs and deductions only.
Reproduce the earlier [cubic sweep](min14_fourcube143.md#replay)
and factorial inputs separately.
