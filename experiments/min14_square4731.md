# The squarefree part and the largest prime at d = 143

For Y = (14! + 17! + 24! + 143!)/959920164403200 and U = 10¹⁸,

    Y = b t²  implies  b > L = 4731 U

for positive integers b and t. Combine the [previous bound](min14_order1400.md)
with the full sweep of (1400 U, 4731 U] below. All 71 [blocks](min14_square4731_prefix.csv)
are present. The filename preserves the history of the computation.
There are 15602932800 left classes, 10796394306 candidates through 139
and zero through 599. The [3331 unit counts](min14_square4731_bins.csv)
sum to the same intermediate total.

## Five prime factors above one bound

Put K = 192 · 2⁴⁴. Every prime divisor of Y exceeds K by the
[factorial certificate](min14_exact143.md). Suppose Y is powerful,
Ω(Y) ≥ 13 and only one prime b occurs to an odd exponent. It is
the squarefree part of Y, so b > L. If its exponent exceeds three
or some prime exceeds b, at least five factors counted with multiplicity
are at least b. Eight other factors exceed K. This would imply

    Y > K⁸ b⁵,     floor((Y/K⁸)^(1/5)) = 4730968027384675461005 < L.

Thus **b is the largest prime and occurs exactly three times**.
In fact for every other prime p, remove b³ and p² to get
K⁸ b³ p² < Y, hence

    p ≤ 4730920068866827753369,     b − p > 79931133172246631.

In the [previous table](min14_odd143_orders.csv) this rules out
eight orders in the coprime square-cube family and six outside it.
The digits in each order correspond to increasing primes.

* Original 50 lists, removed orders 222232, 22432, 24232, 2632,
  42232, 4432, 6232 and 832.
* All remaining orders of 22225, 2245 and 256 disappear, namely
  22225, 2245, 2425, 4225, 265 and 625.

The [new table](min14_square4731_orders.csv) has **24 of 50 lists
with 144 orders** and **46 lists with 285 orders overall**. The
[checker](min14_square4731.py) compares this single exclusion rule
with a fresh enumeration by prime bounds. The [tests](min14_square4731_tests.py)
derive all 144 orders separately using the [suffix argument](min14_suffix143.md)
with the new square bound. Whether Y is powerful remains open.

## Two square-cube representations force the coprime family

A prime exponent at most eight admits two nonnegative splittings
2i + 3j precisely for six and eight. By the [exponent cap](min14_fourcube143.md)
and the new table, two different pairs in Y = x² y³ are possible
only for **236, 238 and 2236**. Each is in the original coprime
family. In 236 and 2236 both pairs are coprime. In 238 only the
pair with the eighth power entirely in the square is coprime.
In particular, if S = 14! + 17! + 24! + 143! has four unordered
products of two nontrivial perfect powers, the [two lifts](min14_sum143.md)
give at least two representations S = X² V³ with gcd(X,V) = 6.
Both small coefficient pairs have gcd 6 and are supported on the
primes dividing S/Y.

Write the two pairs as (a, b r²) and (a r³, b), where b is the
prime of exponent three and r is the prime of exponent six or eight.
With Z = 135000 U we have a > Z, b > L and Y = a² b³ r⁶. Therefore

    r ≤ 165843580163850466786,     b > 28 r,     a > 814 r.

Moreover (b r²/a)² = (b r²)⁵/Y > (L K²)⁵/Y > K² by the same
five-factor comparison. In the other direction
(a r³/b)³ = (a r³)⁵/Y > (Z K³)⁵/Y > K⁶. Thus one cube base
exceeds K times its square base and the other square base exceeds
K² times its cube base.

## Coverage

Test Y = b t² on 1400 U < b ≤ 4731 U. Since Y is a unit modulo 8 and
at all odd primes through 599, b must be 3 modulo 8 and must belong to
Y times the unit squares at each such prime. Use the CRT partition of
[the previous computation](min14_square446.cpp). Put T = 104637938632760,
C = 21328433545881. The least nonnegative residue v of b/C modulo T
determines h by b = Cv + T(h − C). Row [i,j) tests iT/4331 ≤ v < jT/4331.
The blocks have width 61 in this index, with 71 required in total.

The [builder](min14_square4731_build.py) checks the source hashes and
changes only the interval selection and window width of the production
code. The runtime check on consecutive windows ensures that at most
two reads cover all possible h for a left class. The endpoint tests
discard padding. Scalar and vector controls check local rules, CRT
classes, masks, 387 sampled rows and injected endpoints. Both controls verify the left
populations of all 71 blocks. These agree with the 1400-unit table. The first four
new blocks also agree with a 256-word replay of the 224-word windows,
including the 3331 unit counts.

## Replay

From experiments on 64-bit Linux with Python 3.11+, GCC and GMP run

    set -eu
    tmp=$(mktemp -d)
    python3 -BSO min14_square4731_build.py "$tmp/src"
    python3 -BSO -c 'from min14_square4731_build import build, Path, argv; build(Path(argv[1]),256)' "$tmp/wide"
    flags="-O3 -std=c++17 -march=native -fopenmp"
    for name in src wide
    do
        g++ $flags "$tmp/$name/min14_square446.cpp" -lgmpxx -lgmp -o "$tmp/$name/run"
        OMP_NUM_THREADS=8 "$tmp/$name/run" 0 244 > "$tmp/$name/out" 2> "$tmp/$name/bins"
    done
    testfile="$tmp/src/min14_square446_test.cpp"
    g++ $flags "$testfile" -lgmpxx -lgmp -o "$tmp/test"
    g++ -std=c++17 -O3 "$testfile" -lgmpxx -lgmp -o "$tmp/scalar"
    "$tmp/test" min14_square4731_prefix.csv
    "$tmp/scalar" min14_square4731_prefix.csv
    python3 -BSO min14_square4731_tests.py "$tmp/src/out" "$tmp/src/bins" "$tmp/wide/out" "$tmp/wide/bins"
    set -- "$tmp/src/out" "$tmp/src/bins"
    OMP_NUM_THREADS=8 "$tmp/src/run" 244 4331 > "$tmp/rest" 2> "$tmp/restbins"
    set -- "$@" "$tmp/rest" "$tmp/restbins"
    python3 -BSO min14_square4731.py "$@"

For a split replay supply consecutive pairs of block and bin files.
All cuts must be multiples of 61. Raw bins include 1400 initial zeros.
With no paths only archived data and deductions are checked.
