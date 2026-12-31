# A common cubic test for 23333, 2336 and 239 at d = 143

**Partial scan.** The [saved rows](min14_fourcube143_prefix.csv) cover
10240 of 17653 blocks, numbered from zero. They contain 44246677078
admissible left classes, 5769296908 candidates through modulus 241 and
zero through 997. The blocks are in a modular coordinate. They do
not give an initial interval of the square base. No new global
lower bound or list exclusion follows from this prefix.

## Target

Write Y = (14! + 17! + 24! + 143!)/959920164403200 and K = 192 · 2⁴⁴.
For Y = x² y³ with Ω(y) ≥ 4, the [exact factorial](min14_exact143.md)
gives y > K⁴. Therefore

    x ≤ floor(sqrt(Y/K¹²)) = 134937592297110235738705.

The [prior scan](min14_cube6500.md) already gives x > 6500 · 10¹⁸.
The present sweep tests the necessary local conditions throughout

    6500 · 10¹⁸ < x ≤ 135000 · 10¹⁸.

A complete negative sweep would force Ω(y) ≤ 3 in every representation,
even when x and y share a prime. This single argument would address
three of the original 50 lists and six prime orders. In 23333 assign
all four threes to the cube base. In 2336 assign 3, 3 and 6 to it.
In 239 assign 3 and 9. In each case this leaves the prime with
exponent two as x. The [weight comparison](min14_weight143.md)
gives the six orders 33332, 3362, 3632, 6332, 392 and 932.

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
    "$tmp/run" 0 10240 > "$tmp/prefix.csv"
    "$tmp/test" "$tmp/prefix.csv"
    "$tmp/scalar" "$tmp/prefix.csv"
    python3 -BSO min14_fourcube143.py --prefix "$tmp/prefix.csv"
    python3 -BSO min14_fourcube143_tests.py

For the rest use disjoint half-open block ranges ending at 17653.
Pass all output paths to both C++ tests and to the
[checker](min14_fourcube143.py) without --prefix. With no paths it
checks the archive only. The earlier inputs have their own
[reproduction steps](min14_exact143.md#reproduction).
