# Gaps between consecutive factors of the 143 residual

Let $Y=(14!+17!+24!+143!)/959920164403200$. For **any**
factorization $Y=x_1\cdots x_n$ with $2\le x_1\le\cdots\le x_n$
and $n\ge2$,

$$
 \max_{1\le i<n}(x_{i+1}-x_i)>103079215104,\qquad
 x_n-x_1\ge103079215216.
$$

In particular, **two consecutive distinct prime divisors of $Y$
are more than $10^{11}$ apart**. This statement needs no assumption
of powerfulness. We check $2^{Y-1}\not\equiv1\bmod Y$ and $Y$ odd,
so the prime factorization has at least two terms counted with
multiplicity. Repeated factors are allowed in the theorem.

If $Y$ is powerful and the largest and smallest prime divisors
differ by **at most 110000000000**, the [order table](min14_centers143_orders.csv)
leaves 11 lists with 69 orders. In the original canonical family
$Y=A^2B^3$ this leaves just **5 lists and 31 orders in this range**.
It is unknown whether this upper bound on the difference holds.
The global counts stay at 61 lists and 30 canonical lists.

## Intervals around the geometric means

Put $L=2^{34}$ and $c_n=\lfloor Y^{1/n}\rfloor$. By the
[27-block factorial calculation](min14_frontier143.md), every prime
of $Y$ exceeds $K=27\cdot2^{44}$. Since $K^{16}>Y$, we have $n\le15$.
For each $2\le n\le15$, no integer in the following interval has a
common prime factor with $Y$.

| Number of factors | Lower endpoint, excluded | Upper endpoint, included |
| --- | ---: | ---: |
| 2 through 10 | $c_n-2L$ | $c_n+2L$ |
| 11 through 15 | $c_n-3L$ | $c_n+3L$ |

These are translated factorial products. The [central records](min14_centers143.csv)
span $(c_n-2L,c_n+2L]$ for all 14 values of $n$.
The [outer records](min14_centers143_edges.csv) adjoin one interval
of length $L$ at each end for the last five values. All 24 products
and their inverses agree in two directions.

For $(a,b]$ use the [existing interpolation](min14_factorial143.cpp)
without changing its arithmetic. The [driver](min14_centers143.cpp)
starts with samples $a+1,a+2$ instead of $1,2$. For a block length $d$,
the polynomial in $i$ is

$$
 f_d(i)=\prod_{j=1}^d (a+id+j).
$$

It has degree $d$ and $f_{2d}(i)=f_d(2i)f_d(2i+1)$. Thus the same
interpolation from $d+1$ consecutive values applies. Multiplying
the first $d$ samples gives the product over $(a,a+d^2]$ modulo $Y$.
All interpolation denominators are checked units. For the reverse
run use $Y-b-1$ as the initial shift. The successive factors are
congruent to $-b,-(b-1),\ldots$ and all saved lengths are even.
Hence the reverse rows certify suffixes $(b-d^2,b]$.

Both directions check all samples for $d\le32$ and samples $d+1$
and $4d+1$ at every interpolation stage by direct multiplication.
The first saved product in each direction has length $2^{16}$ and
is checked directly in Python. There are **220 records** including
the intermediate products and their modular inverses. For every
complete interval the product must be a unit, so each of its factors
is a unit as claimed. Inverse checks by themselves do not establish
the products.

## Eleven to fifteen factors

The geometric mean is strictly between $c_n$ and $c_n+1$.
Put $a=c_n-3L$, $b=c_n+3L+1$. At least one factor is at most $a$,
and at least one is at least $b$. Thus some consecutive gap is at
least $b-a=6L+1$.

Suppose exactly $i$ factors are at most $a$, and let $d$ be an upper
bound on the spread $x_n-x_1$ with $d<b$. Every factor lies between
$b-d$ and $a+d$. Consequently

$$
 (b-d)^i b^{n-i}\le Y\le a^i(a+d)^{n-i}.
$$

The first numeric column below gives the least integer $d$ passing
these inequalities for at least one $i$. It is only a lower bound on
the actual spread. All smaller $d$ fail by monotonicity.

| $n$ | Lower bound | Possible $i$ at $d=110000000000$ |
| ---: | ---: | ---: |
| 11 | 113387136612 | none |
| 12 | 103079215215 | 6 |
| 13 | 111669145399 | none |
| 14 | 103079279630 | 7 |
| 15 | 110441003870 | none |

The spread is even since all factors are odd. This rounds the uniform
lower bound up to 103079215216. The [controls](min14_centers143_tests.py)
recover each threshold independently by taking floor and ceiling roots
of the two endpoint inequalities for each cut.

## Two to ten factors

Here the stronger spread bound $x_n-x_1>600000000000$ follows from
the sum of the factors. Put $W=\sum_i x_i$, $T=n^nY$ and
$z=\lfloor T^{1/n}\rfloor$. We check $z^n<T$. By AM-GM, $W>z$.
Also $W\equiv n+Y-1\bmod 4$ since each $x_i-1$ is even and all products
of two or more of these differences vanish modulo 4. Let $w$ be the
least integer above $z$ in this residue class.

Set $v_i=nx_i-W$. Then $\sum_i v_i=0$ and
$T=\prod_i(W+v_i)$. The quadratic coefficient in the expansion is
$\sum_{i<j}v_i v_j=-\sum_i v_i^2/2$. If $|v_i|\le B$ and
$\sum_i v_i^2\le Q$, this gives

$$
 W^2-\frac{T}{W^{n-2}}\le
 \frac Q2+\sum_{j=3}^n {n\choose j} B^j W^{2-j}.
$$

The left side increases with $W$ and the right side is nonincreasing.
For both rows below the [integer checker](min14_centers143.py) verifies
the strict reverse inequality at $w$ for every $2\le n\le10$.

| Hypothesis | $B$ | $Q$ |
| --- | ---: | ---: |
| Spread at most $d=600000000000$ | $nd$ | $n^3 d^2/4$ |
| Every consecutive gap at most $g=6L$ | $n(n-1)g$ | $n g^2\sum_{i<j}(j-i)^2$ |

For the first row the sum of squared distances from the mean is at
most the sum of squared distances from the midpoint of the range.
For the second row use $\sum_i v_i^2=n\sum_{i<j}(x_j-x_i)^2$
and $x_j-x_i\le(j-i)g$. This proves both assertions for short products.

## A direct count in the narrow range

Take the prime factorization with repetitions. Suppose $Y$ is
powerful and the spread is at most 110000000000. The table forces
a split into two sides of equal weight 6 or 7. An equal prime cannot
straddle the split. Every part on either side is a prime exponent
at least two. Write the exponents in order of increasing prime,
using a bar for the split. For example, 24|33 means that the two
smaller primes have exponents 2 and 4, followed by two primes of
exponent 3.

* At weight 6 the ordered compositions are 6, 24, 42, 33 and 222.
  The two sides must have combined gcd one. Indeed $Y$ is a
  nonsquare modulo 13 and a noncube modulo 43. This leaves 33 on
  one side and 24, 42 or 222 on the other, giving six orders.
* At weight 7 the choices are 7, 25, 52, 34, 43, 223, 232 and 322.
  The pair 7|7 is impossible since $Y$ is not a seventh power modulo
  43. This leaves 63 orders. The canonical family permits only
  34, 43, 223, 232 and 322 on each side, giving 25 of these orders.

| Canonical list | Orders in the range |
| --- | ---: |
| (2,3,3,4) | 4 |
| (2,2,2,3,3) | 2 |
| (3,3,4,4) | 4 |
| (2,2,3,3,4) | 12 |
| (2,2,2,2,3,3) | 9 |

There is a further restriction on the **squarefree part** $B_0$
of $Y$, the product of its primes with odd exponent. In all 11 lists
it has exactly two prime factors. At weight 12 both come from the
33 side of the split. At weight 14 each side contributes one prime.
Using the endpoints $a,b$ above for the relevant $n$ and
$d=110000000000$ gives

$$
\begin{aligned}
 n=12:\quad &B_0\in[(b-d)^2,a^2]\ \cup\ [b^2,(a+d)^2],\\
 n=14:\quad &B_0\in[(b-d)b,a(a+d)].
\end{aligned}
$$

The first range lies strictly between $585175847\cdot10^{30}$ and
$585175853\cdot10^{30}$. The second lies strictly between
$16947379\cdot10^{26}$ and $16947386\cdot10^{26}$.
In particular, a prime squarefree part forces spread above
110000000000 in every powerful case.

This argument uses the factorial bounds and small power checks directly.
The [order audit](min14_order143.csv) gives the same 69 orders when
split independently. The table preserves all 50 original decisions
and the other 31 open lists. A blank final column for an open list
excludes only the stated range of spreads.

## Replay

From the experiments directory on a 64-bit system with GMP and
OpenMP, use the following commands. The original long run can be
reused if its full raw output is available.

    flags="-std=c++17 -O3 -march=native -fopenmp"
    g++ $flags min14_centers143.cpp -lgmpxx -lgmp -o centers
    g++ $flags -DCENTER_EDGES min14_centers143.cpp -lgmpxx -lgmp -o edges
    g++ $flags min14_factorial143.cpp -lgmpxx -lgmp -o factorial
    OMP_NUM_THREADS=6 ./centers > central.csv
    OMP_NUM_THREADS=2 ./edges > outer.csv
    ./factorial --test > controls.csv
    ./factorial --long > long.csv
    python3 -S -O min14_centers143.py central.csv outer.csv long.csv
    python3 -S -O min14_centers143_tests.py controls.csv

The Python checker without arguments checks only the archives and
their consequences. A split central run can use inclusive ranges
such as 15 15 and 2 14. Concatenate the outputs in descending order
of $n$, keeping the first header only. See the [factorial record](min14_frontier143.md)
for the old prefix, small controls and 20H, 21H and 27H evidence.
The small run has extra rows at 524288 and 786432. The controls check
all 12 products directly and compare the ten shared rows by index.
