# A four-factor cube base at d = 143

Let Y = (14! + 17! + 24! + 143!)/959920164403200 and
K = 27 · 2^44 = 474989023199232. Use the [factorial calculation](min14_frontier143.md)
for the strict lower bound K on every prime of Y. The [new scan](min14_cube127.cpp)
gives the following unconditional, computer-assisted implication for
**any** representation by positive integers, including noncoprime ones.

> If Y = z² u³ and Ω(u) ≥ 4, then Ω(u) = 4 and z is prime.
> Every prime of u is smaller than z. In particular the largest prime
> of Y occurs exactly twice.

Here Ω counts multiplicity. The only possibilities in this case are
(2,3,9), (2,3,3,6) and (2,3,3,3,3). Two other lists are excluded, giving
**72 open lists in 10 canonical families**. The 33 coprime square-cube
cases all survive. The tuple (14,17,24,143) remains undecided.

## Proof

Set Z = 127 · 10^18. The scan below shows that if z divides Y and
Yz is a cube, then z > Z. For Y = z² u³ we have Yz = (zu)³.
Since K^16 > Y, we have 2Ω(z) + 3Ω(u) ≤ 15. Thus when Ω(u) ≥ 4,
z is prime and Ω(u) = 4. Write u = r s t v with prime factors, allowing
repetitions. For **each** choice of r,

    Z² K⁹ r³ < Y < Z⁵ K⁹.

Hence r < Z < z. The right inequality uses the actual 27H checkpoint.
It fails at 26H with this Z. The greatest integer x with K⁹ x⁵ < Y
is 126681512991050402867, just below Z. The greatest r allowed by
Z² K⁹ r³ < Y is 126469632160334304603. If r occurs three times,
Z² K³ r⁹ < Y further gives r ≤ 30557498612803761.

As Y is 3 modulo 8 it is nonsquare. Of the five multiplicity partitions
of 4 for u, this rules out (4) and (2,2). The remaining partitions
(3,1), (2,1,1), (1,1,1,1) give exactly the three lists above. In
(2,3,3,6), transferring the sixth power from A² to u³ is essential:
for Y = p² q³ r³ s⁶, use z = p, u = q r s². The canonical coprime
bases would be A = p s³ and B = q r.

In either (3,5,6) or (3,3,3,5), take z equal to the fifth-power prime.
Then Y/z² is a cube and its cube root has four prime factors counted
with multiplicity, one of them z. This contradicts the strict ordering.
The two lists belonged to the (2,3,5) and (3,5) families respectively.

## Consequences across the lists

The [row audit](min14_cube127_lists.csv) starts with the 74 previous
lists. The last two columns identify the exponent receiving the Z
bound (blank if none) and the resulting status. In addition to the
two exclusions, twelve open lists get a stronger prime bound. Three
are (5,6), (3,5), (3,3,5) outside the canonical square-cube family.

Whenever a unique exponent is 2 modulo 3 and all the others are 0
modulo 3, the prime at that exponent can serve as z. This improves
the [earlier](min14_mixed143.csv) strict prime floor from 5 · 10^18
to Z in nine of the [33 cases](min14_base143.md):

    (2,3)  (2,9)  (3,8)  (2,3,3)  (2,3,6)  (2,3,9)
    (2,3,3,3)  (2,3,3,6)  (2,3,3,3,3)

In (3,8) the floor applies to the eighth-power prime itself.
For all 33 cases A > Z follows from YA = (AB)³.

To account for every representation Y = z² u³, for each exponent e
choose the multiplicity j in u with 0 ≤ j ≤ e/3 and j ≡ e mod 2.
Its multiplicity in z is (e−3j)/2. The [checker](min14_cube127.py)
counts assignments for the fixed primes of each hypothetical list.

| Minimum Ω(u) | Maximum Ω(u) | Assignments per list | Lists |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 24 |
| 1 | 3 | 2 | 8 |
| 2 | 2 | 1 | 23 |
| 2 | 4 | 2 | 2 |
| 3 | 3 | 1 | 14 |
| 4 | 4 | 1 | 1 |

## Exhaustive local computation

A divisor z of Y is odd and a unit at all tested moduli. For 9 and
every prime p ≡ 1 mod 3 up to 997, require Yz to be a unit cube.
The program forms these sets directly by cubing all units. It starts
from 1 modulo 2. At modulus m with previous period d and representative
a, the m lifts a + kd for 0 ≤ k < m visit each residue modulo m exactly
once since gcd(d,m) = 1. Keep exactly the lifts satisfying the rule.

Through 67 this gives 70963200 representatives. The two final lifts
at 73 and 79 multiply this by 24 and 26, yielding 44281036800 progressions
with period T = 36178783601968098. All lift arithmetic is below T.
For each representative 0 < a < T, 56 words cover a + kT for
0 ≤ k < 3584 and 3584T > Z. A mask bit for modulus m is computed
using a mod m and T mod m. Ten such masks cover 97 through 193.
The code forms candidates in unsigned 128-bit arithmetic, discards
those above Z and checks all later rules individually.

The [64 rows](min14_cube127.csv) partition the first 70963200 indices
into half-open ranges in the order generated, each with both final
lifts. Altogether 2443715316 candidates passed through 193 and
none passed all tests. These counts are for the fixed Y alone.
The [control](min14_cube127_test.cpp) checks all residue sets via
Euler's criterion (unit cubes modulo 9 are ±1), every mask bit, 4096
progressions by a scalar loop and artificial all-pass rows at and
around the inclusive endpoint.

## Replay

First replay the [previous calculations](min14_frontier143.md), including
the original long C++ factorial run. To reproduce the new part, in
experiments on 64-bit Linux with GCC, GMP and Python 3.11+:

```sh
set -eu
tmp=$(mktemp -d)
for n in min14_cube127 min14_cube127_test; do
  g++ -O3 -march=native -std=c++17 -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_cube127_test"
OMP_NUM_THREADS=8 "$tmp/min14_cube127" > "$tmp/run"
python -S -O min14_cube127.py "$tmp/run"
```

The scan used the additional GCC flag -mprefer-vector-width=512 on
an AVX-512 machine. The program does not depend on this flag.
Running Python alone checks archived counts and integer consequences.
The absence of hits requires the C++ computation.
