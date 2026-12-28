# Products of perfect powers for the full sum at 143

Write

$$
S=14!+17!+24!+143!,\qquad
F=\frac{S}{2^{11}3^5},\qquad
Y=\frac{S}{959920164403200}.
$$

Suppose $P,Q>1$ are integer perfect powers, with no coprimality
requirement. The following bounds are unconditional.

| Product | Strict lower bound for $\lvert P-Q\rvert$ |
| --- | ---: |
| $S$ | $10^{104}$ |
| $F$ | $10^{101}$ |
| $Y$ | $10^{96}$ |

In particular the first gap exceeds $10^{-20}\sqrt S$.
There are either **zero, two or four** unordered pairs for $S$.
If four exist, no pair has contributions within a factor of $10^{26}$.
Existence of even one pair would be equivalent to powerfulness.
These conclusions leave that question open.

## From the small valuations to the full sum

The valuations of $S$ at 2, 3, 5, 7, 11 and 13 are respectively
11, 5, 2, 3, 3 and 2. Indeed

$$
S=2^{11}3^5\cdot65^2 77^3\cdot Y,\qquad
\gcd(Y,959920164403200)=1.
$$

In a product of two perfect powers with exponents $m\le n$, the
valuation at each prime is a nonnegative linear combination of $m,n$.
For both $S$ and $F$ the valuations at 5 and 7 force $m=2,n=3$.
Thus we can always call the square $P$ and the cube $Q$. The prime
5 divides only the square and 7 only the cube.

For each $Y=x^2y^3$, the corresponding products $P=(ux)^2$,
$Q=(vy)^3$ are exactly as follows.

| Product | $u$ | $v$ |
| --- | ---: | ---: |
| $S$ | 3120 | 462 |
| $S$ | 390 | 1848 |
| $F$ | 65 | 77 |

In fact $2i+3j=11$ gives $(4,1)$ or $(1,3)$, and $2i+3j=5$
gives just $(1,1)$. The other small valuations have unique assignments.
Removing these prime powers gives the inverse map to $x,y$.
Every integer exponent at least 2 is $2i+3j$ for some $i,j\ge0$.
This also proves the equivalence with powerfulness.

The [representation bound](min14_gap143.md) gives at most two
pairs for $Y=x^2y^3$. Therefore $S$ has zero, two or four pairs.
For a single pair of bases $x,y$ the two squares in the table differ
by a factor of 64 and the cubes by the inverse factor. With two
pairs of bases, write them as $(a,br^2)$ and $(ar^3,b)$, where
$r>K=27\cdot2^{44}$, $a>Z=6500\cdot10^{18}$ and
$b>L=446\cdot10^{18}$ by the same proof. For both lifts of the first,

$$
Q/P\ \ge\ (462^3/3120^2)\,(br^2)^6/Y>10^{68}.
$$

For both lifts of the second pair,

$$
P/Q\ \ge\ (390^2/1848^3)\,(ar^3)^4/Y>10^{26}.
$$

The multiplicity and ratio arguments use the earlier factorial and
local certificates. The absolute gaps below use only the fixed integers
and interval sweeps.

## Three translated intervals

For the first two products $M=S,F$ in the gap table, write
$P-Q=M/(vy)^3-(vy)^3$. The right side decreases strictly with $y$.
For each row below, put $g=\lfloor M^{1/6}/v\rfloor$,
$a=g-w/2,\ b=g+w/2$. If $E$ denotes the stated gap bound, the
[integer checker](min14_sum143.py) verifies

$$
M-(va)^6>E(va)^3,\qquad (vb)^6-M>E(vb)^3.
$$

It suffices to check $a<y\le b$. The tests are on $y$ relative to
**$Y$** even for the full sum. In all cases $Y=y(xy)^2$, so $y$
is 3 modulo 8 and belongs to $Y$ times the nonzero squares at all
odd primes through 599.

| $v$ | $w/10^{18}$ | Through 89 | Through 139 | Through 599 |
| ---: | ---: | ---: | ---: | ---: |
| 462 | 3 | 10869179602 | 9720524 | 0 |
| 1848 | 1 | 3623066961 | 3243584 | 0 |
| 77 | 2 | 7246155685 | 6483342 | 0 |

The [C++ program](min14_balance143_check.cpp) uses the
[translated CRT sweep](min14_balance143.md) with two partitions.
The interval for each $v$ has the same endpoints in both. In
$y-a=Cz+Th-CT$ the classes on the left are $0\le z<T$.

| Build | $T$ | $C$ | Left classes | Right classes per period |
| --- | ---: | ---: | ---: | ---: |
| Default | 1614654342840 | 4763274217 | 145672800 | 26943840 |
| Alternate | 1774946392440 | 4333111937 | 173638080 | 22604400 |

The alternate build also forces the scalar mask construction.
The two runs share the interval and intersection code. Compare
[full sum](min14_sum143.csv) and [alternate full sum](min14_sum143_alt.csv),
then [remaining product](min14_core143.csv) and [alternate remaining product](min14_core143_alt.csv).
The [controls](min14_sum143_tests.cpp) recompute the local residues by
reducing the factorials modulo $959920164403200p$ before division.
They check each table by Euler's criterion and inject synthetic hits
around both endpoints at eight different bit positions.

For the third product $Y$ in the gap table, the [sixth-root window](min14_balance143.md)
already handles the square times cube case. Exponents from 2 through 4
either reduce to this case or make $Y$ a square or cube, excluded modulo
8 and 31 respectively. If a factor is $t^n$ for $n\ge5$, then
$5\le n\le772$ since $2^n\le Y<2^{773}$. Put $h=\lfloor Y^{1/(2n)}\rfloor$.
For every $6\le n\le772$ the checker evaluates $Y/t^n-t^n$ at
$h,h+1$. These values are respectively above $10^{96}$ and below
$-10^{96}$. For $n=5$ the same test works at $h-100,h+100$, and none
of the intervening 199 integers divides $Y$.

## Pairwise coprime products and the 50-list family

Now require all factors to be pairwise coprime perfect powers greater
than one. Count unordered factorizations by factor values. If $S$ is
powerful, a shortest such factorization has four or five factors.

In a coprime product every prime power must go entirely to one factor.
The different prime valuations $2,3,5,11$ force four distinct factors.
A valuation 7 forces one more. All [61 surviving lists](min14_order143.csv)
have maximum exponent at most 9. In particular **$2^{11}$ is an isolated
factor in every coprime product**, regardless of length. No other
valuation is divisible by 11.

In a shortest product, a prime of exponent $e$ joins a factor whose
required exponent divides $e$. Among the exponents that occur only
6 admits two choices, and no list has two sixes. This constructs the
minimum and gives the counts. A separate recursion partitions the
labelled primes into blocks with exponent gcd at least two and checks
both the minimum and its multiplicity for every list.

| Lists for $Y$ | Number of lists | Minimum length for $S$ | Number of shortest products per list |
| --- | ---: | ---: | ---: |
| Neither 6 nor 7 | 48 | 4 | 1 |
| Containing 6 | 4 | 4 | 2 |
| Containing 7 | 9 | 5 | 1 |

In particular, $S$ admits a coprime product of the form
$2^{11}\cdot3^5\cdot P\cdot Q$ with $P$ a square and $Q$ a cube
exactly when $Y$ admits coprime square and cube bases. In the
[original 50 lists](min14_cube6500_lists.csv) this is the family with
30 lists still open. If $2/3\le P/Q\le3/2$, its reduced ratio satisfies

$$
1<\tfrac23\cdot77^3/65^2\ \le x^2/y^3\le\
\tfrac32\cdot77^3/65^2<167.
$$

The representation of $Y$ is then unique. Of the 34 middle orders in
the [earlier comparison](min14_balance143_orders.csv), five have all
suffix sums of $w_i-6(w_i\bmod2)$ nonpositive. Such orders force
$x^2/y^3<1$ by the increasing-prime argument. The following **29 orders**
remain in this ratio range, with the digits giving the exponents of $Y$
by increasing prime.

    32 43 223 232 243 332 334 423 2223 2332 2334 2343 3232 3234 3243
    3322 3324 3342 3423 3432 4332 22332 23223 23232 23322 32223 32232 32322 33222

### The same ratio restriction on the two factors of S

Suppose instead that $2/3\le P/Q\le3/2$ in a two-power product
of the full sum, and that the underlying $Y=x^2y^3$ is the canonical
assignment. For each scale in the first table of lifts we now need

$$
 (2/3)v^3/u^2\le x^2/y^3\le(3/2)v^3/u^2.
$$

Compare the [suffix bounds](min14_balance143.md) with these endpoints.
For $v=462$ we obtain precisely the previous 29 orders. For $v=1848$
the bounds leave 55 orders, of which 623 would give four pairs for
$S$. The separation proved above excludes that order in this range.
This leaves the same 29 orders and the following 25 more.

    443 2243 2423 3443 4223 4343 4433 22223 22343 22433 23243 23423
    24233 24323 32243 32423 34223 42233 42323 43223 222233 222323 223223 232223 322223

For all 25 additional orders $x$ has exactly four prime factors
counted with multiplicity. Put $V=3\cdot1848^3Y/(2\cdot390^2)$.
If $p$ and $q$ are the least and greatest primes in $x$, then
$p^{16}\le x^4\le V$ and $q^4 K^{12}<x^4$. Exact integer roots give

$$
474989023199232<p\le687640812237329,\qquad q\le2086391757902242.
$$

Only the existing $27\cdot2^{44}$ factorial bound enters this
calculation. No comparability assumption is available in general.
The total number of open lists has not changed.

## Replay from experiments

Use 64-bit Linux with GMP, C++17 and Python 3.11+.

~~~sh
set -eu
flags="-std=c++17 -O3 -march=native -fopenmp"
export OMP_NUM_THREADS=8
for tag in default alt
do
    mode=""
    if [ "$tag" = alt ]; then mode="-DSUM143_ALT"; fi
    g++ $flags $mode min14_balance143_check.cpp -lgmpxx -lgmp -o run
    g++ $flags $mode min14_sum143_tests.cpp -lgmpxx -lgmp -o control
    ./control
    ./run --sum > "sum-$tag.csv"
    ./run --core > "core-$tag.csv"
done
python3 -S -O min14_sum143.py sum-default.csv sum-alt.csv core-default.csv core-alt.csv
~~~

With no file arguments Python checks the archives and deductions.
For the previous $Y$ gap and the input bounds, follow the
[earlier replay](min14_balance143.md). This is a computer-assisted
argument without Lean formalization.
