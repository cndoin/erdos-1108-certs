# The reduced sum for d = 143

The [next calculation](min14_cap143.md) reduces this historical list to 131.

This is an unconditional computational reduction. It leaves **191 possible
exponent multisets** for a single integer. It does not decide whether
this integer is powerful. No form of abc is assumed. This is not a Lean proof.

Put D = 959920164403200 = 2^11 · 3^5 · 5^2 · 7^3 · 11^3 · 13^2,
C = 646354171 and Y = (14! + 17! + 24! + 143!)/D = C + 143!/D.
The [integer checker](min14_live143.py) verifies the division and gcd(D,Y) = 1.
Thus the original sum is powerful exactly when Y is powerful.

## Bounds and enumeration

The [prime coverage](min14_rough143.csv) lists consecutive intervals
open on the left and closed on the right. The [program](min14_rough143.cpp)
enumerates the primes in blocks of 100 million integers with PrimeSieve
and uses GMP to check divisibility of Y directly for every prime. It finds
zero divisors among 66,227,858,344 primes through B = 1,800,000,000,000.
The interval counts agree with primecountpy. The counts alone do not
certify nondivisibility. The program must be replayed.

Write Y = product p_i^a_i with distinct prime bases. Because B^18 < Y < B^19,
the exponents sum to at most 18. For every prime q up to 18 the checker
supplies a small prime m with q dividing m−1 and Y^((m−1)/q) neither
0 nor 1 modulo m. Thus Y cannot be a q-th power. The exponents have gcd
one and at least two entries. If Y is powerful all entries are at least 2.
Enumerating the integer partitions with these restrictions gives 256 lists.

Use the [previous square-class proof](min14_joint.md) for the strict
bound 10^18 on the squarefree part of Y. When exactly one exponent is odd,
the corresponding prime is the squarefree part. For odd q, if exactly one
entry is nonzero modulo q with residue e, write Y = z^e u^q where z is
its prime. The following entries give strict lower bounds on z.

| q | e → bound |
|---:|:---|
| 3 | 1, 2 → 10^18 |
| 5 | 1 → 6 · 10^18, 2 → 10^17, 3 → 10^18, 4 → 10^17 |
| 7 | 1 → 10^15, 4 → 10^17, 6 → 10^18 |
| 11 | 2 → 10^18 |

The rows for (5,4) and (7,1) are from the [joint run](min14_joint.csv).
The other eight are in [extra](min14_extra143.csv) and [high](min14_high143.csv).
They use [the same verifier](min14_joint.cpp) in single-index mode,
where both mask bits denote d=143. Each row tests odd integers z from 1
through the stated bound inclusive. The moduli are q² and all primes
m ≤ 1200 with q dividing m−1. At each modulus Y is a unit. One mode
enumerates the coset Y^(1/e mod q) times q-th powers of units. The second
tests z^(e φ(m)/q) = Y^(φ(m)/q) modulo m and reverses the initial lifting
order. Both use the same final progression traversal. The column
union_survivors counts values after nine additional mask filters. The
last column counts those passing every modulus.

For each prime use the maximum of B and every applicable bound. Multiply
the resulting bounds raised to the corresponding exponents. Y must be
strictly larger than this product. The [256-row table](min14_live143.csv)
records the product as an integer coefficient times a power of ten.
For (2,11) the eleventh-power and square restrictions force both bases
above 10^18, giving a product above 10^234. For (3,6,7) the cubic
restriction on the seventh power gives Y > B^9 · 10^126, also impossible.
The pattern (2,3) still passes. A separate FLINT run for d=143 reached
its 800-second time limit without a valuation-one witness. Its outcome
is not an input to this calculation.

## Reconciliation with the older 410

The [second enumeration](min14_live143_tests.py) starts from the former
410, updates the common prime bound, and uses the entire older rule set
with and without the eight new rows. The direct partition calculation
above uses just the eleven bounds including squares. Both routes give
the same final set. Intermediate counts refer to the second route.

| Common bound | Earlier rules | With eight new rows |
|---:|---:|---:|
| 40,000,000,000 | 410 | 403 |
| 150,000,000,000 | 319 | 309 |
| 500,000,000,000 | 247 | 240 |
| 800,000,000,000 | 236 | 221 |
| 1,000,000,000,000 | 236 | 218 |
| 1,800,000,000,000 | 205 | 191 |

By number of distinct primes from 2 through 8 the counts are
12, 50, 59, 41, 20, 7, 2. Nine distinct primes would require all
squares at total exponent 18. With eight, only seven squares and one
cube, or six squares and two cubes, survive.

## What d = 142 tells us

Let X = C + 142!/D = P H, with [certified prime P](min14_d142.py)
occurring exactly once. Then Y = 143 X − 142 C. The
[character check](min14_adjacent143.py) gives Jacobi symbols
(Y/P) = (Y/H) = −1 even though (Y/X) = +1. This requires no primality
assumption on H. The squarefree part b of Y has those same two negative
signs. In the one-cube case that prime must satisfy both conditions.
In the two-cube case the two primes must have opposite signs in each
coordinate. Among the 191 lists there are 63 with exactly one odd
exponent and 86 with exactly two. The checker also gives the fifth-power character required
of a single exceptional prime modulo P. These restrictions do not
contribute to the numerical reductions above. A congruence for arbitrary
units alone cannot dispose of the remaining lists, as explained in
the [unit argument](min14_joint.md).

## Replay

Run the previous square and historical local checks in [min14_joint.md](min14_joint.md).
Use a 64-bit Linux environment with GCC, OpenMP, GMP and Python 3.11+.
The older enumeration imports python-flint 0.9.0. The new partition
enumeration and character checks only need the Python standard library.
The prime scan uses the PrimeSieve 4.2 sources bundled with pyprimesieve
0.1.6. The two prime ranges can take many minutes. Run in experiments.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=6
python -m pip download --no-deps --no-build-isolation --no-binary=:all: -d "$tmp" pyprimesieve==0.1.6
(
  cd "$tmp"
  echo 'a35ff1fe6453ba3c6e833dd1ac4719a23644e6130294159366eeaea96f1894a5  pyprimesieve-0.1.6.tar.gz' | sha256sum -c -
  tar xf pyprimesieve-0.1.6.tar.gz
  cd pyprimesieve-0.1.6/primesieve/src
  g++ -std=c++17 -O3 -march=native -c *.cpp
)
src="$tmp/pyprimesieve-0.1.6/primesieve/src"
g++ -std=c++17 -O3 -march=native -fopenmp -I"$src" min14_rough143.cpp "$src"/*.o -lgmpxx -lgmp -o "$tmp/rough"
"$tmp/rough" > "$tmp/coverage"
"$tmp/rough" --upper >> "$tmp/coverage"
diff -u min14_rough143.csv "$tmp/coverage"
g++ -std=c++17 -O3 -march=native -fopenmp min14_joint.cpp -lgmpxx -lgmp -o "$tmp/local"
for which in extra high; do
  flag=--143
  if [ "$which" = high ]; then flag=--143-high; fi
  "$tmp/local" "$flag" > "$tmp/a"
  "$tmp/local" "$flag" --euler > "$tmp/b"
  diff -u "$tmp/a" "$tmp/b"
  diff -u "min14_${which}143.csv" "$tmp/a"
done
python -S -O min14_adjacent143.py
python -I -S -O min14_live143.py > "$tmp/live"
diff -u min14_live143.csv "$tmp/live"
python -O min14_live143_tests.py
```

To cross-check the prime counts with primecountpy 0.2.1, run
`python -c 'from primecountpy import prime_pi as pi; print([pi(k*10**9) for k in (40,150,500,800,1000,1800)])'`.
