# Square classes for the odd exponent at d = 143

**Partial coverage.** The [blocks](min14_square4731_prefix.csv) cover
56 of 71 CRT blocks, with 12306533889 left classes, 8515525278 candidates
through 139 and zero through 599 in those blocks. The [unit counts](min14_square4731_bins.csv)
are the totals over exactly these blocks. They do not cover all residue
classes in any one unit interval. **No change to the 1400-unit bound
or to the [order table](min14_odd143_orders.csv) follows.**

## Why this endpoint

Let U = 10¹⁸, Y = (14! + 17! + 24! + 143!)/959920164403200 and
K = 192 · 2⁴⁴. Every prime dividing Y exceeds K by the
[factorial certificate](min14_exact143.md). Suppose Y is powerful
with Ω(Y) ≥ 13 and has just one prime b of odd exponent. If this
exponent exceeds three or b is not the largest prime, at least five
factors counted with multiplicity are at least b. Hence

    K⁸ b⁵ < Y,     b ≤ 4730968027384675461005 < 4731 U.

This gives a common target for 14 orders, eight from the original
50 lists. In particular it applies to every order still open for
22225, 2245 and 256. The [checker](min14_square4731.py) derives the
targets from the preceding table. Ruling them out by this argument
requires the full interval, starting from the [earlier bound](min14_order1400.md).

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
classes, masks, 387 sampled rows and injected endpoints. The left
populations for this partition are identical to the previous sweep,
so both controls can use the completed 1400-unit table. The first four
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
    "$tmp/test" min14_square1400.csv
    "$tmp/scalar" min14_square1400.csv
    python3 -BSO min14_square4731_tests.py "$tmp/src/out" "$tmp/src/bins" "$tmp/wide/out" "$tmp/wide/bins"
    set -- "$tmp/src/out" "$tmp/src/bins"
    if [ 3416 -gt 244 ]; then
        OMP_NUM_THREADS=8 "$tmp/src/run" 244 3416 > "$tmp/rest" 2> "$tmp/restbins"
        set -- "$@" "$tmp/rest" "$tmp/restbins"
    fi
    python3 -BSO min14_square4731.py "$@"

For a split replay supply consecutive pairs of block and bin files.
All cuts must be multiples of 61. Raw bins include 1400 initial zeros.
With no paths only archived data and deductions are checked.
