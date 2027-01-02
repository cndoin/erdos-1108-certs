# Second-prime bounds for 3233 and 353 at d = 143

**Partial sweep only.** The [archive](min14_twoorders143_prefix.csv)
covers 10240 of 17653 modular blocks. It gives no increase in the
square-base floor. The [current table](min14_square4731_orders.csv)
and all counts are unchanged.

Let Y = (14! + 17! + 24! + 143!)/959920164403200, U = 10¹⁸ and
K = 192 · 2⁴⁴. For primes in increasing order the two cases are

    3233    Y = p³ q² r³ s³ = q² (prs)³
    353     Y = p³ q⁵ r³    = q² (pqr)³.

Only 3233 belongs to the original 50 coprime lists. In either order
the first prime exceeds K and all the later primes are at least q.
Thus K³ q⁸ < Y. We have

    floor((Y/K³)^(1/8)) = 178744178759029056166771 < 178745 U.

The [completed earlier computation](min14_fourcube143.md) gives
q > 135000 U. This continuation tests Y = x² y³ over the disjoint
interval 135000 U < x ≤ 178745 U with the same local conditions.
The [builder](min14_twoorders143_build.py) changes only the endpoints
of the preceding cubic sweep. A full negative result would remove
these two orders. Neither is removed here.

## Reproduction

Use GMP, GCC and Python 3.11+ on 64-bit Linux. From experiments run

    set -eu
    tmp=$(mktemp -d)
    python3 -BSO min14_twoorders143_build.py "$tmp/src"
    src="$tmp/src/min14_cubetail143"
    g++ -O3 -std=c++17 -march=native -fopenmp "$src.cpp" -lgmpxx -lgmp -o "$tmp/run"
    g++ -O3 -std=c++17 -march=native "${src}_test.cpp" -lgmpxx -lgmp -o "$tmp/test"
    g++ -O3 -std=c++17 -DCUBETAIL_SCALAR "${src}_test.cpp" -lgmpxx -lgmp -o "$tmp/scalar"
    OMP_NUM_THREADS=8 "$tmp/run" 0 10240 > "$tmp/out"
    "$tmp/test" "$tmp/out"
    "$tmp/scalar" "$tmp/out"
    python3 -BSO min14_twoorders143.py "$tmp/out"

The two controls check CRT populations, sampled local masks and endpoints.
The [checker](min14_twoorders143.py) accepts split output files for the
same prefix, compares with the sorted archive and checks left populations
against the previous interval. With no paths it checks only archived data.
