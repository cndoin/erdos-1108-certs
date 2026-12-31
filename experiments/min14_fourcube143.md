# A common cubic test for 23333, 2336 and 239 at d = 143

For the fixed d = 143 sum, every representation Y = x² y³ satisfies
**x > 135000 · 10¹⁸** and **Ω(y) ≤ 3**. This excludes three more
canonical lists. The full question of powerfulness remains open.

The [completed archive](min14_fourcube143_prefix.csv) contains all
17653 blocks, numbered from zero. The original filename is retained
for continuity. The totals are 76277956608 admissible left classes,
9945741357 candidates through modulus 241 and zero through 997.
The SHA-256 digest of the sorted CSV with header and LF endings is

    7a801e7d8038b5e3d9e17eb781032d1aff0fdffe5522d77211f38414e0f35172

Complete rows recovered after interruption were checked against the
saved prefixes. Only missing blocks were computed on resumption.

## Target

Write Y = (14! + 17! + 24! + 143!)/959920164403200 and K = 192 · 2⁴⁴.
For Y = x² y³ with Ω(y) ≥ 4, the [exact factorial](min14_exact143.md)
gives y > K⁴. Therefore

    x ≤ floor(sqrt(Y/K¹²)) = 134937592297110235738705.

The [prior scan](min14_cube6500.md) already gives x > 6500 · 10¹⁸.
The present sweep tests the necessary local conditions throughout

    6500 · 10¹⁸ < x ≤ 135000 · 10¹⁸.

The complete negative sweep, combined with the earlier interval,
forces Ω(y) ≤ 3 even when x and y share a prime. This excludes
three of the original 50 lists and six prime orders. In 23333 assign
all four threes to the cube base. In 2336 assign 3, 3 and 6 to it.
In 239 assign 3 and 9. In each case this leaves the prime with
exponent two as x. The [weight comparison](min14_weight143.md)
gives the six orders 33332, 3362, 3632, 6332, 392 and 932.

## Structure and uniqueness

The [updated table](min14_fourcube143_orders.csv) leaves **24 of the
original 50 lists with 152 orders**. There are **49 open lists in
seven families with 301 orders** overall. The global count changes
by three lists and six orders. In particular, 239 was the last
possible list with an exponent above eight.

The [checker](min14_fourcube143.py) enumerates compositions of total
weight at most 14 with parts at least two and gcd one, using
[the earlier non-power checks](min14_live143.md). Whenever all
exponents except one are divisible by 3 and the exception is 2
modulo 3, the prime at the exception is a possible square base x
and must exceed Z = 135000 · 10¹⁸. Propagating this and the other
floors in increasing prime order is enough to obtain the table.
Separately the [tests](min14_fourcube143_tests.py) work through all
splittings of the old lists as 2i + 3j. They discard a list whenever
**any** splitting has sum of the j values at least four.

Here are consequences that need no assumption about the relative
sizes of the primes. Suppose Y = x² y³, allowing common factors.
If y contained a prime cube, the new bound Ω(y) ≤ 3 would make y
exactly that cube. The [ninth-power exclusion](min14_powerpairs143.md)
rules this out. So y is cube-free. In particular, the squarefree part
of Y, which is the squarefree part of y, contains at most three primes.

There is also a direct proof of the exponent cap. For powerful Y we
can split each exponent e ≥ 2 as 2i + 3j. If e is odd and at least
nine, choose j = 3 at that prime, contradicting cube-freeness of y.
If e is even and at least ten, choose j = 2, giving i ≥ 2. Since Y
is not a square, some other exponent is odd, forcing Ω(y) ≥ 3.
But in that case x is squarefree by the
[earlier two-base argument](min14_weight143.md#restrictions-on-the-two-bases).
Thus every prime exponent of a powerful Y is at most eight.

* If Ω(Y) is even, Ω(y) must be two by parity and the non-square
  test. It cannot be a prime square since Y would then be a square.
  Thus y is the product of two distinct primes. It equals the
  squarefree part of Y, so x and y are uniquely determined.
* If there are two different representations, at most one can have
  squarefree cube base. The other has y = b r² with distinct primes
  b and r. Moving r⁶ to the square yields the two representations
  (x,y) = (a, b r²) and (a r³, b). The [earlier argument](min14_gap143.md)
  gives at most two. Exactly one cube base is prime. The only lists
  admitting both splittings are 236, 238, 256 and 2236.

In the second case a > Z and b > L = 1400 · 10¹⁸ by the
[square-class test](min14_order1400.md). Since Y = a² b³ r⁶,

    r⁶ < Y/(Z² L³),    r ≤ 304867493896794564759,
    b > 4r,             a > 442r.

Moreover (a r³/b)³ = (a r³)⁵/Y > (Z K³)⁵/Y and
(b r²/a)² = (b r²)⁵/Y > (L K²)⁵/Y. Thus the two pairs have
a r³/b > 4.56 · 10³⁸ and b r²/a > 1.60 · 10¹⁴ respectively.

## What each row checks

At 9 and each prime equal to 1 modulo 3 up to 997, x must be in
the class of Y² times the unit cubes. Indeed x = Y²/(xy²)³.
Conversely this class makes Y/x² a cube locally. These are the
exponent-two classes of [the earlier implementation](min14_twocubes.cpp).

For T = 19361591722862298, C = 851615350125649, let v be the
least nonnegative residue of x/C modulo T. With s = T/17653,
row j covers js ≤ v < (j+1)s. For x = Cv + T(h−C) the right
coordinate h is greater than floor((C(T−v)+6500 · 10¹⁸)/T)
and at most floor((C(T−v)+135000 · 10¹⁸)/T).
Use the [same partition and masks](min14_cubetail143.md#partition-and-exact-endpoints)
with the **new** classes and endpoints. The [build script](min14_fourcube143_build.py)
checks three source digests and writes the adapted C++ sources into
a fresh directory. The separate C++ test checks the character of x²
against that of Y. It checks every supplied block population and
samples endpoints and masks. Scalar and SIMD checks use the same
input rows. The [Python tests](min14_fourcube143_tests.py) compare
the local images by three calculations and reject the exponent-one
archive, incomplete coverage in full mode and damaged rows.

## Replay

From experiments on 64-bit Linux with GMP, Python 3.11+ and GCC run

    set -eu
    tmp=$(mktemp -d)
    python3 -BSO min14_fourcube143_build.py "$tmp/src"
    src="$tmp/src/min14_cubetail143"
    g++ -O3 -std=c++17 -march=native -fopenmp "$src.cpp" -lgmpxx -lgmp -o "$tmp/run"
    g++ -O3 -std=c++17 -march=native "${src}_test.cpp" -lgmpxx -lgmp -o "$tmp/test"
    g++ -O3 -std=c++17 -DCUBETAIL_SCALAR "${src}_test.cpp" -lgmpxx -lgmp -o "$tmp/scalar"
    "$tmp/run" 0 17653 > "$tmp/full.csv"
    "$tmp/test" "$tmp/full.csv"
    "$tmp/scalar" "$tmp/full.csv"
    python3 -BSO min14_fourcube143.py "$tmp/full.csv"
    python3 -BSO min14_fourcube143_tests.py

For a split replay use disjoint half-open block ranges covering
0 through 17652. Pass all paths to both C++ tests and to the Python
checker. With no paths the checker uses the archive only. Reproduce
the [prior square-base interval](min14_cube6500.md) and the
[192H factorial](min14_exact143.md#reproduction) separately.
