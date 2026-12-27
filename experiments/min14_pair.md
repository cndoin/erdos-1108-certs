# Unconditional restrictions for d = 143 and 142

For S = 14! + 17! + 24! + d!, put D = 959920164403200, C = 646354171
and R = S/D = C + d!/D. This experiment concerns the [17 residual
indices](README-min14.md). The pair satisfies R(143) = 143 R(142) − 142 C
and gcd(R(142),R(143)) = 1. D is powerful, coprime to each R, so S is
powerful exactly when R is powerful.

**Historical snapshot.** This calculation predates the [direct exclusion of 142](min14_d142.py). Without any abc assumption, if R is powerful,
it has between two and nine distinct prime factors. With nine, there can
only be one, two or three cubes, with all other factors being squares of
distinct primes. This is a finite computational argument, not a Lean proof.

## Size and local restrictions

1. The [segmented prime check](min14_rough40.cpp) covers every prime
   through B = 40,000,000,000. The product of the 17 reduced integers
   has gcd one with the prime product in each block. The three runs
   cover 455,052,511, 427,154,205 and 829,748,717 primes, respectively.
   The only overlapping endpoints are composite. Thus all prime divisors
   of each R exceed B.
2. R is not a perfect power by an exact FLINT test, also checked in the
   earlier integer root computation. Its prime exponents have gcd one.
   If it is powerful then every exponent is at least two.
3. If precisely one exponent is odd, its prime exceeds 10^16 by the
   [square-class check](min14_split.md). The bound actually holds for the
   product of all primes with odd exponents.
4. For q = 3, 5, 7 suppose precisely one exponent is not divisible by q.
   Its prime must respectively exceed 10^14, 10^13, 10^12 by the new
   local tests below. If several bounds apply to one prime take the
   maximum. Bounds on different primes can be used simultaneously.

For either index, R ≤ R(143) < 10^233. Since B^22 > R(143), all
exponents sum to at most 21. Ten distinct primes would require either
ten squares (impossible) or nine squares and one cube. In the latter case
R > B^18 · 10^48 > R(143). For nine primes, the only possibilities other
than the stated three have all exponents even, a single fifth power, or
a cube and a fourth power with seven squares. A lone odd exponent in the
last two patterns forces R > B^16 · 10^80 or R > B^18 · 10^48,
respectively. These comparisons use B = 40,000,000,000 and
R(143) < 10^233.

## Local test with one exceptional exponent

Write R = z^e u^q where z is the exceptional prime and 1 ≤ e < q is
its exponent reduced modulo q. We allow all positive odd integers z in
the search. At every modulus m used here R is a unit, so z and u are
units. If e t ≡ 1 modulo q, z must belong to R^t times the subgroup of
q-th powers of units modulo m. Indeed R^t/z is a q-th power. The
independent test uses z^(e φ(m)/q) ≡ R^(φ(m)/q) modulo m, a necessary
condition by Euler's theorem.

The [C++ verifier](min14_exception.cpp) uses q² and every prime p ≤ 997
with p ≡ 1 modulo q. For m ≤ 89 the R residues coincide across the
17 indices. Starting from odd z, retain all allowed lifts modulo each
successive coprime modulus. In the cubic case the last three common
tests are applied to the resulting progressions instead of expanding
the period. Every positive z through the inclusive limit lies in one
such progression or fails a necessary test. For larger primes a bit
mask tracks the possible indices separately. No integer reaches the
end with a nonempty mask. Both modes agree on [every row](min14_exception.csv),
including the number remaining after the common tests. They use different
residue generation, residue tests and lifting orders but share the final
progression traversal. These are necessary conditions only.

## Exponent multisets

For an unordered list of exponents, multiply the individual strict lower
bounds raised to those exponents. Discard the list if the product is at
least R. The [17-row summary](min14_pair.csv) uses the same definitions
as the earlier [baseline](min14_patterns.csv). Each new column adds a
restriction to the preceding one.

| d | Baseline | Prime bound and square classes | + cubes | + fifth powers | + seventh powers |
|---|---:|---:|---:|---:|---:|
| 143 | 1259 | 476 | 461 | 456 | 456 |
| 142 | 1259 | 476 | 459 | 454 | 453 |

The [full list](min14_pair_list.csv) is the union for the pair. A flag
of one means only that these tests did not reject the multiset. The 453
lists for 142 form a subset of those for 143. Only (3,4,6,6), (3,4,12)
and (7,10) pass for 143 alone. A second enumeration generates partitions
by total exponent, checks the gcd of the other exponents for each prime,
and compares every list. These are patterns for two fixed integers,
not counts of solutions.

## Replay

Run in experiments on 64-bit Linux with GCC, GMP, OpenMP and Python
3.11+ with python-flint 0.9.0. The Python enumeration assumes the preceding
coverage tests passed. The square-class check is the earlier certificate.
Run the original min14.py separately to verify the reduction to 17 indices.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -O3 -std=c++17 -fopenmp min14_recheck.cpp -o "$tmp/square"
"$tmp/square"
g++ -O3 -std=c++17 -fopenmp min14_rough40.cpp -lgmpxx -lgmp -o "$tmp/rough"
"$tmp/rough"
"$tmp/rough" --upper
"$tmp/rough" --final
g++ -O3 -std=c++17 -fopenmp min14_exception.cpp -lgmpxx -lgmp -o "$tmp/local"
"$tmp/local" > "$tmp/a"
"$tmp/local" --euler > "$tmp/b"
diff -u min14_exception.csv "$tmp/a"
diff -u "$tmp/a" "$tmp/b"
python -O min14_pair.py > "$tmp/summary"
diff -u min14_pair.csv "$tmp/summary"
python -O min14_pair_list.py > "$tmp/list"
diff -u min14_pair_list.csv "$tmp/list"
python -O min14_pair_check.py
python -O min14_pair_tests.py
```

The separate PARI attempts for 142 and 143 each hit a 360-second limit.
A shared FLINT search hit a 370-second limit. No new valuation-one
witness resulted. Those attempts are not used as mathematical inputs.
