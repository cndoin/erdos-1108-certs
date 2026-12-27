# A seven-prime bound for d = 143

Let Y = (14! + 17! + 24! + 143!)/959920164403200. The divisor is powerful
and coprime to Y. This calculation is unconditional and specific to that
integer. It gives necessary conditions for Y to be powerful and leaves
**131 exponent multisets**. The entire d=143 case remains open.

The [subsequent factorial calculation](min14_factorial143.md) reduces
these 131 lists to 106. The seven-prime cap still applies.

## Why eight primes are impossible

Use the following bounds from the scans below. Every prime divisor of Y
exceeds B = 8,400,000,000,000. The squarefree part b, the product of
primes occurring to odd exponents, exceeds L = 3 · 10^18. Exact integer
arithmetic gives

    B^17 < Y < B^18,    B^14 L^3 > Y,    B^12 L^5 > Y.

The exponents therefore sum to at most 17. The [small modular
witnesses](min14_live143.py) exclude perfect powers, so the exponents
have gcd one. If Y is powerful, each exponent is at least two. Eight
distinct prime divisors would require eight squares or seven squares and
a cube. The former is a perfect square. In the latter the cubed prime
is b and Y would exceed B^14 L^3.

For seven distinct primes there are at most three units of exponent
beyond seven squares. Distributing them gives one, two or three cubes
with all other entries equal to two, unless a fourth or fifth power
occurs. A lone fourth power gives a square. A fourth power and a cube
would give Y > B^14 L^3, and a fifth power would give Y > B^12 L^5.
Thus only the following three seven-prime patterns survive.

| Squares | Cubes k | Strict lower bound for b | Inclusive upper bound for b |
|---:|---:|---:|---:|
| 6 | 1 | L | 68778966436135688377617407 |
| 5 | 2 | B² | 28421162383641906229412083027955890 |
| 4 | 3 | B³ | 11744324073078138698816941454629539512151658 |

Here b is the product of the k cubed primes. The upper endpoint is the
largest integer t with t³ B^(14−2k) < Y. Both endpoints are checked by
the [tests](min14_cap143_tests.py). In each case b is 3 modulo 8 since
Y/b is an odd square. The [two Jacobi signs](min14_adjacent143.py)
at the coprime parts of the adjacent reduced sum for d=142 are both −1.
Among all 131 surviving lists, 48 have one odd entry and 49 have two.
In the first case its prime must carry both negative signs. In the second
case the two primes must have opposite signs in each coordinate.
These sign conditions are separate from the count.

## Reconciliation

The [audit](min14_cap143.csv) assigns the first decisive test to each of
the [previous 191 patterns](min14_live143.md). Its lower product is
coefficient times ten raised to power_of_ten. For each prime take the
maximum of the applicable bounds before multiplying powers. The new
bounds interact with each other, so attribution depends on the order.

| Step | Removed | Remaining |
|:--|--:|--:|
| Replace the common prime bound by B | 55 | 136 |
| Raise the squarefree bound to L | 4 | 132 |
| Exceptional cube modulo seventh powers | 1 | 131 |

Of the first 55 exclusions, 11 have one cube and even exponents
summing to 14. The earlier squarefree bound 10^18 already suffices
with the prime bound 5,750,000,000,000. All other 44 have total
exponent 18, excluded by B^18 > Y.

For (2,6,7), (4,4,7), (2,2,4,7) and (2,2,2,2,7), the seventh-power
prime is b. All four imply Y > B^8 L^7, which exceeds Y by direct
comparison. The last pattern (3,7,7) gives Y = z³ u⁷. The new seventh-power
test forces z > 2 · 10^17, giving the contradiction Y > (2 · 10^17)^3 B^14.
Each of these five lists passes when only the common prime bound is raised.
Each also passes with the stronger local tests and the previous common bound.

A separate enumeration starts from all nondecreasing exponent lists
with sum at most 17 and gcd one. It tests the gcd of all entries except
one and recovers the same 131 lists. The counts for 2 through 7 distinct
prime divisors are 12, 39, 41, 25, 11 and 3. The maximum single exponent
is 11. In particular (2,3) survives. The 131 lists describe one fixed
integer. No list is asserted to be realized, and this is not a Lean proof.

## Computational evidence

* The [prime scan](min14_rough143.cpp) continues the previous intervals
  using the same PrimeSieve and GMP checks. The [five new intervals](min14_extend143.csv)
  are open on the left and closed on the right. They contain 226,234,341,504
  primes, bringing the cumulative count to 292,462,199,848. The program
  checks divisibility individually. Prime counts cross-check coverage
  but do not prove nondivisibility.
* For the [square-class scan](min14_pair_square18.cpp), the
  [new intervals](min14_square143.csv) are (10^18, 2 · 10^18] and
  (2 · 10^18, 3 · 10^18]. Together with the [original interval](min14_joint.md)
  these cover all possible b up to L. The filters through 37 have
  period T = 29682952539240. For lower endpoint A shift every base
  by A − (A mod T). This preserves the initial residue conditions.
  For any admissible integer n in the block, n minus that shift lies
  in (0,10^18 + T). Its remainder modulo T is an enumerated base.
  The 528 words cover 64 · 528 offsets, sufficient since
  64 · 528 · T > 10^18 + T. Later masks are indexed by the shifted
  residue and the endpoints are checked explicitly. The [mask check](min14_pair_mask_check.cpp)
  verifies all mask bits, lift sets, interval coverage and final filters.
* If Y = z³ u⁷, then at every unit modulus z lies in the coset Y^5
  times the seventh powers since 3 · 5 = 1 mod 7. The [local verifier](min14_joint.cpp)
  tests odd z through 2 · 10^17 inclusive, modulo 49 and every prime
  m ≤ 1200 congruent to 1 modulo 7. The second mode uses Euler's criterion
  and reverses the lifting order. Both share the final progression traversal.
  Of [2,251 survivors](min14_seventh143.csv) after the first nine mask
  filters, none passed every modulus.

A separate FLINT search for a valuation-one witness on this fixed sum
completed without a witness. A PARI run reached its 1,200-second limit.
Neither search is used in the proof. The list of 16 open indices is unchanged.

## Replay

Run the previous [d=143 certificate](min14_live143.md) first. Use the
same 64-bit Linux environment and working directory, experiments.
The commands below reuse its tmp and src variables, compiled PrimeSieve
objects and OpenMP settings. The scans can take tens of minutes.

```sh
set -eu
g++ -std=c++17 -O3 -march=native -fopenmp -I"$src" min14_rough143.cpp "$src"/*.o -lgmpxx -lgmp -o "$tmp/rough"
"$tmp/rough" --extend > "$tmp/extend"
diff -u min14_extend143.csv "$tmp/extend"
for n in min14_pair_square18 min14_pair_mask_check min14_joint; do
  g++ -std=c++17 -O3 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_pair_mask_check"
"$tmp/min14_pair_square18" --extend > "$tmp/squares"
diff -u min14_square143.csv "$tmp/squares"
"$tmp/min14_joint" --143-seventh > "$tmp/one"
"$tmp/min14_joint" --143-seventh --euler > "$tmp/two"
diff -u "$tmp/one" "$tmp/two"
diff -u min14_seventh143.csv "$tmp/one"
python -S -O min14_cap143.py > "$tmp/cap"
diff -u min14_cap143.csv "$tmp/cap"
python -S -O min14_cap143_tests.py
python -c 'from primecountpy import prime_pi as pi; from min14_cap143 import POINTS; print([(n,pi(n*10**9)==k) for n,k in POINTS])'
```
