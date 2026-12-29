# Ten additional prime-order exclusions at 143

Let $Y=(14!+17!+24!+143!)/959920164403200$ and $U=10^{18}$. For
positive integers, with no coprimality hypothesis, the two new bounds are

$$
 Y=b t^2\ \Longrightarrow\ b>L=1400U,\qquad
 Y=z^2 w^5\ \Longrightarrow\ z>F=220U.
$$

The first applies in particular to the squarefree part of $Y$.
The [order table](min14_order1400.csv) starts from the original 50
canonical square-cube lists, retaining their 20 earlier exclusions,
and includes the 31 other open lists. Ordering the exponents by
**increasing prime**, five more orders in the canonical family and
five outside it are impossible.

| Scope | Before | After the square test | After both tests |
| --- | ---: | ---: | ---: |
| 30 open canonical lists | 205 | 200 | 200 |
| Other 31 lists | 227 | 223 | 222 |
| All 61 lists | 432 | 423 | 422 |

No entire exponent list disappears. The question of powerfulness
at 143 remains open. The calculations below are unconditional and
use integer comparisons throughout.

## A short proof of the ten changes

The word 362 means $Y=q^3 r^6 p^2$ with $q<r<p$ prime.
Use the [earlier bound](min14_cube6500.md) $p>Z=6500U$ in
$Y=p^2(qr^2)^3$.

* In 3224, 3242, 3422, 32222, 722, 524, 542 and 5222 the first
  prime is the only prime of odd exponent. It exceeds $L$ and
  the total multiplicity is 11. This would give $Y>L^{11}>Y$.
* In 362 the prime $q$ exceeds $L$. Even $r\ge q$ would give
  $Y>Z^2 L^9>Y$. Thus for **every** $Y=p^2 q^3 r^6$ with distinct
  primes the prime of exponent six is the smallest. Indeed
  $r^6<Y/(Z^2 L^3)$ also implies $r<p$.
* In 255, write $Y=z^2(uv)^5$ with $z<u<v$. The second test
  gives $Y>F^{12}>Y$.

The first five canonical exclusions are 362 and the four words
starting with 3 in the first bullet. For the three comparisons the
greatest integers $s$ with the indicated product strictly below $Y$
are as follows.

| Product | Greatest $s$ |
| --- | ---: |
| $s^{11}$ | 1398919032819506396694 |
| $Z^2 s^9$ | 994359705952281056666 |
| $s^{12}$ | 24190408226032532129 |

The [checker](min14_order1400.py) raises the affected prime bounds
in 22 lists, including 12 canonical lists. For each ordered word
use the [prior prime floors](min14_gap143.md) with the two new bounds.
If $p_i>h_i$ then $p_i>\max_{j\le i}h_j$. Reject the order if
the product of these running maxima raised to the listed exponents
is at least $Y$. An [independent enumeration](min14_order1400_tests.py)
starts with all ordered compositions of weight at most 15, parts
at least 2 and gcd one. At each position it uses the gcd of the other
exponents to derive applicable tests, then divides a budget of $Y-1$
by each required power. It reproduces the same 422 words.
In the canonical family the largest prime has exponent 2, 3 or 4
in 84, 92 or 24 orders respectively.

For the list $(2,3,9)$ the coprime assignment puts the entire
ninth power into the cube. The [earlier table](min14_balance143_orders.csv)
now marks 130 for order 392 and 310 for order 932. This changes
its canonical comparison counts to 106, 65 and 34 for large $x$,
large $y$ and the middle range. After the new exclusions the counts
are 101, 65 and 34. Neither correction affects the middle range.

## A prime of exponent exactly three

For any $Y=x^2 y^3$, define $R=x^2/y^3$. Since $Y=y(xy)^2$,
we get $y>L$ and $y^8/x^2=y^{11}/Y>(1004/1000)^2$.
More importantly,

$$
 10^{-70}\le R\le200
 \quad\Longrightarrow\quad
 y\text{ is squarefree and some prime of }Y\text{ has exponent }3.
$$

This implication does not need the enumeration of exponent lists.
Let $K=27\cdot2^{44}$ from the [factorial record](min14_frontier143.md).
If $y=b u^2$ with $b$ squarefree and $u>1$, then $b$ is the
squarefree part of $Y$, so $y>LK^2$. This forces
$R=Y/y^6<Y/(LK^2)^6<10^{-70}$.
If $y\mid x$, put $z=x/y$. Then $Y=z^2 y^5$, and

$$
 R^5=(z^2/y)^5=z^{12}/Y>F^{12}/Y>200^5.
$$

The last inequality would fail with $219U$ in place of $220U$.
In the stated range $y$ must therefore have a prime divisor that
does not divide $x$. Squarefreeness gives exponent exactly three.

For the [previous middle range](min14_balance143.md), which contains
$10^{-17}\le R\le167$ and lies inside the range just proved, the
new implication rules out 25 and 255. The removed middle orders are
25, 255, 525 and 552. The order 255 is already impossible globally
and is counted only once. This leaves **14 lists with 60 orders**
in the comparison, including 10 canonical lists with 34 orders.
The larger interval ending at 200 is used for the implication only.

When two representations exist, write $Y=a^2 b^3 r^6$ with $a$
cube-free, $b$ squarefree and $r$ prime as in the
[normalization proof](min14_gap143.md). Then $a>Z$, $b>L$ and

$$
 r\le838013969016486744381,\qquad 4a>31r,\qquad 3b>5r.
$$

In particular $r$ is smaller than both reduced bases.
The representation $(x,y)=(a,br^2)$ now gives
$(y/x)^2=y^5/Y>(LK^2)^5/Y>8848685747^2$.

## The 954 additional square intervals

Use the [earlier scan](min14_powerpairs143.md) through $446U$.
In the [continuation](min14_square446.cpp) put $A=446U$ and $B=1400U$.
Keep the same CRT variables $0\le v<T$ and integer $h$, with
$z=Cv+T(h-C)$, $T=104637938632760$ and $C=21328433545881$.
The candidate $z$ must be 3 modulo 8 and in $Y$ times the nonzero
squares modulo every odd prime through 599. For $a\le v<b$ the
condition $A<z\le B$ implies

$$
 C+\lfloor A/T\rfloor-\lfloor Cb/T\rfloor\le h
 \le C+\lceil B/T\rceil-\lfloor Ca/T\rfloor.
$$

Indeed $h>C+(A-Cb)/T$ and the left endpoint differs from that
real lower bound by less than one. This signed expression also
covers $h>C$. For each word of 64 admissible values of $h$ let $s$
be its last value. Skip it while $Cv+Ts<CT+A$. Equality is impossible
for admissible odd $v$. Starting with the first unskipped word,
read 64 words. A further word starting at $h'$ is unnecessary if
$T(h'-s)>B-A$. Otherwise read 64 more words. The program checks
that every omitted suffix satisfies this inequality. Exact clipping
uses both original endpoints.

All 71 [block counts](min14_square1400.csv) of admissible left
classes match the earlier ones, totaling 15602932800. The new
[interval counts](min14_square1400_bins.csv) sum to 3092129856
through 139, with **zero hits through 599**. Adding the earlier 446
intervals gives 4537772357 through 139. Of all rows, 903 required a
second read, all in translates [2257,2318). Repeating that entire
block with 80 words per read gave no second reads and identical
counts in every interval, totaling 43559681 through 139.

The [controls](min14_square446_test.cpp) verify the congruences,
CRT lists, masks and 387 sampled rows and inject hits at both
endpoints and adjacent positions. They independently count every
block by a histogram modulo $61\cdot71$ before translation.
Portable and AVX-512 builds matched every bin for translates
0, 2165 and 4330, with 713861, 714665 and 715059 candidates through
139 respectively. The original mode reproduced the old totals
333716, 332765 and 334291 on the same translates.

## Two fifth-power intervals

In $Y=z^2w^5$ one has $z=Y^3/(zw^3)^5$. Use the fifth-power
classes from [the old calculation](min14_cosets143.md), including
modulus 25. Write $T,C$ for the products of the two lists of moduli
in the split called s5 in [the source](min14_cosets143.cpp).

* The [two batch runs](min14_order5.cpp) use $z=Cv+Th-jCT$
  for $j=0,1$ with both representatives reduced. Exchanging the
  two CRT lists leaves all counts unchanged. In the upper interval
  only the search endpoints shift. The residue tests still use $z$.
* The [scalar pass](min14_order5_check.cpp) verifies $z^2w^5=Y$
  directly at each modulus. It uses $z=Th-Cv$, $0\le v<T$ and
  extends the sorted list of $h$ beyond $C$ by the necessary prefix.
  For interval $(A,B]$ it tests $Cv+A<Th\le Cv+B$. The left class
  now represents $-Cv$ modulo $T$. The CRT fixes $v$ uniquely, and
  then $z$ determines $h$. The scalar pass enumerates every survivor.

| Interval in units of $U$ | CRT pairs | Through the next five filters | Through 599 |
| --- | ---: | ---: | ---: |
| (0,100] | 17401164425 | 5467479 | 5 |
| (100,220] | 20881088591 | 6562646 | 11 |

The [counts](min14_order5.csv) include both wraps. All
[16 survivors](min14_order5_hits.csv) fail the original equation
modulo 601, 631 or 641. None divides $Y$. Only the congruences are needed.

## Replay

Run from the experiments directory on 64-bit Linux with GMP, OpenMP
and Python 3.11 or later. Use the linked earlier computations for the
old bounds. The long factorial output may be reused. Its 4H prefix,
20H, 21H and 27H digests, direct controls and all inverses are checked.

    set -eu
    flags="-std=c++17 -O3 -march=native -fopenmp"
    g++ $flags -DSQUARE1400 min14_square446.cpp -lgmpxx -lgmp -o sq
    g++ $flags -DSQUARE1400 min14_square446_test.cpp -lgmpxx -lgmp -o sqtest
    OMP_NUM_THREADS=9 ./sq > blocks 2> bins
    ./sqtest blocks
    for name in low high
    do
        opt=""
        if [ "$name" = high ]; then opt=-DFIFTH_CONTINUE; fi
        g++ $flags $opt min14_order5.cpp -lgmpxx -lgmp -o batch
        g++ $flags $opt min14_order5_check.cpp -lgmpxx -lgmp -o scalar
        ./batch > "$name.batch"
        ./scalar > "$name.scalar"
    done
    g++ $flags min14_factorial143.cpp -lgmpxx -lgmp -o fac
    ./fac --long > long.csv
    python3 -S -O min14_order1400.py long.csv low.batch low.scalar high.batch high.scalar blocks bins
    OMP_NUM_THREADS=9 ./sq 2257 2318 > b64 2> t64
    sed 's/end=1400,words=64/end=1400,words=80/' min14_square446.cpp > wide.cpp
    g++ $flags -DSQUARE1400 wide.cpp -lgmpxx -lgmp -o wide
    OMP_NUM_THREADS=9 ./wide 2257 2318 > b80 2> t80
    python3 -S -O min14_order1400_tests.py b64 t64 b80 t80

The scanner emits zeros in bins 1 through 446 in extension mode.
The checker requires those zeros and stores only the new bins.
Instead of one blocks/bins pair the checker also accepts consecutive
pairs split at multiples of 61. The archived run used boundaries
0, 732, 1464, 2196, 2928, 3660 and 4331. Without arguments the
Python scripts check only archives and deductions. Reproducing the
arithmetic requires the C++ sweeps.
