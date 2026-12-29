# Comparing the square and the cube at d = 143

Put $Y=(14!+17!+24!+143!)/959920164403200$.
For **every** representation $Y=x^2y^3$ by positive integers, including
representations with common factors,

$$
|x^2-y^3|>10^{96}.
$$

The [earlier gap](min14_gap143.md) concerns $|x-y|$. The two
inequalities cover different ranges. This new gap uses the exact
factorial sum alone. A second result, using the previous prime
bounds, restricts which of the [50 historical lists](min14_cube6500_lists.csv)
could have comparable square and cube contributions.

## A window centered at the sixth root

Take $g=585175850142102398066164753880950505982$,
$a=g-5\cdot10^{17}$, $b=g+5\cdot10^{17}$. We check

$$
g^6<Y<(g+1)^6,\qquad Y-a^6>10^{96}a^3,\qquad b^6-Y>10^{96}b^3.
$$

The function $Y/t^3-t^3$ strictly decreases on the positive real
axis. At $t=y$ it equals $x^2-y^3$. Thus a counterexample requires
$a<y\le b$. Since $Y=y(xy)^2$ and $Y$ is a unit modulo 8 and all
odd primes through 599, necessarily

* $y\equiv Y\equiv3\bmod8$,
* $y$ is $Y$ times a nonzero square modulo every such prime.

The [first scan](min14_balance143.csv) and an [independent scan](min14_balance143_check.csv)
give these counts for the **same** interval of length $10^{18}$.

| Last prime | Remaining integers |
| ---: | ---: |
| 89 | 3623133488 |
| 139 | 3242354 |
| 599 | 0 |

This interval is remote from the origin. The squarefree lower bound
of $446\cdot10^{18}$ is unchanged.

The [first implementation](min14_balance143.cpp) writes $y=s+u$
with $s$ the greatest multiple of $29682952539240$ at most $a$.
This period contains 8 and all odd primes through 37. It leaves
538876800 classes for $u$. Translate the lookup tables for all
larger primes by $s$ and check every bit against Euler's criterion.
The [original loop](min14_pair_square18.cpp) covers 528 words in
each class and trims to $a-s<u\le b-s$. Its two final test slots
both use the fixed value for 143, so the final counter is divided
by two. The intermediate counts visit each candidate just once.

The [second implementation](min14_balance143_check.cpp) computes the
factorials by recurrence. It translates every test by $a$ and sets

$$
y-a=Cv+Th-CT,\quad 0\le v<T,\quad
T=1614654342840,\quad C=4763274217.
$$

Here $T$ is 8 times the product of 3, 5, 7, 11, 29, 41, 47, 53 and
59. The complementary odd primes through 59 give $C$. Coprimality
determines $v$ uniquely modulo $T$ and then $h$ uniquely as an
integer. The filters at divisors of $T$ depend only on $v$, those at
divisors of $C$ only on $h$. There are 145672800 allowed left classes
and 26943840 right classes per period. Repeat the right classes up to
$C+\lfloor10^{18}/T\rfloor$. For decreasing $v$ traverse the sorted
right classes by two increasing indices, keeping exactly

$$
 C(T-v)<Th\le C(T-v)+10^{18}.
$$

The first and last words are clipped to these indices. Intersect
masks through 89, then through 127 and check larger primes individually.
The scalar and vector mask builders use the same residue sets.

## What the size ratio forces

Now use the [27H factorial certificate](min14_frontier143.md).
Every prime of $Y$ exceeds $K=27\cdot2^{44}$. Define

$$
 R=\frac{x^2}{y^3}=\frac{x^4}{Y}=\frac{Y}{y^6},\qquad
 D=(Y/K^{24})^{1/7},\qquad U=K^{16}/Y.
$$

We have $D<10^{-17}$ and $167<U<168$. Thus the following restrictions
for $D\le R\le U$ apply in particular to $10^{-17}\le R\le167$.

* If $\Omega(x)\ge4$, then $x>K^4$ and $R>U$. If $\Omega(y)\ge3$,
  then $R<Y/K^{18}<D$. Here multiplicities count.
* In the middle range, $x$ is cube-free and $y$ squarefree. Otherwise
  $x$ would be a cube or $y$ a square by these budgets, contrary to
  the nonpower tests for $Y$. The representation is **unique**.
  At a prime, changing $2i+3j=e$ requires adding a nonzero multiple
  of $(3,-2)$ to $(i,j)$, impossible with $0\le i<3,\ 0\le j<2$.
* There are at most five distinct primes. The [ordered comparison](min14_balance143_orders.csv)
  leaves the following 16 lists in this range, with one digit per
  exponent in sorted order.

| Bases in the middle range | Possible lists | Orders by increasing prime |
| --- | --- | ---: |
| Coprime | 23, 34, 223, 233, 234, 334, 2223, 2233, 2334, 22233 | 34 |
| Sharing a prime | 25, 235, 237, 255, 345, 2235 | 30 |

Every one of these lists has a prime outside $y$. Consequently
$\operatorname{rad}(Y)>Ky>10^{53}$, using $y^6\ge Y^2/K^{16}$.
In the coprime case $\operatorname{rad}(Y)^4\ge x^2 y^4=Yy$
gives $\operatorname{rad}(Y)>10^{67}$.

### Comparison in increasing prime order

Write $p_1<\dots<p_s$ for the primes, $w_i$ for their exponents in
$Y$ and $b_i$ for their exponents in $y$. Put $p_0=K$,
$c_i=w_i-6b_i$, $t_i=p_i/p_{i-1}$ and take the suffix sums
$W_i=\sum_{j\ge i}w_j$, $C_i=\sum_{j\ge i}c_j$. Then

$$
 R=K^{C_1}\prod_i t_i^{C_i},\qquad
 Y=K^{W_1}\prod_i t_i^{W_i}.
$$

For $m/n=\min_i C_i/W_i$, $n>0$, this proves
$R^n>Y^m K^{nC_1-mW_1}$. The maximum gives the reverse bound.
Both are strict because all $t_i>1$ and the ratios are nonconstant,
as checked in every row. Compare by integer arithmetic with $U^n$
or, after taking seventh powers, with $D^{7n}$. For instance in
order 343 the coefficients are $-3,4,-3$ and the maximum is $1/7$,
so $R^7<Y/K^{24}$. That order cannot occur in the middle range.

The table takes all [432 previously retained orders](min14_order143.csv).
When there are two assignments it counts each separately. The canonical
assignment puts even exponents in the square and odd multiples of three
in the cube, exactly as in the earlier 50-list audit.
For (2,3,9) this puts the whole ninth power in the cube. An earlier
version used the squarefree part instead, exchanging the labels on
the two assignments for each of 392 and 932. Correcting this moves
two canonical orders from the first column to the second. The 34
middle orders and all counts across both assignments are unchanged.

| Scope | Forced $R>U$ | Forced $R<D$ | Middle still possible | Total |
| --- | ---: | ---: | ---: | ---: |
| Canonical assignment in the 30 open square-cube lists | 106 | 65 | 34 | 205 |
| All assignments in the 61 lists | 209 | 177 | 64 | 450 |

The [checker](min14_balance143.py) also constructs the middle candidates
directly, distributing at most three prime factors of $x$ and two of
$y$, with the caps just proved. Reject a common exponent divisor by
the nonpower tests. The [prior bounds](min14_cosets143.md) exclude 57
because $(100\cdot10^{18})^5(10\cdot10^{18})^7>Y$.
This gives 97 orders before testing the ratio. For each suffix try
$m=C_i,n=W_i$ and test the signs of **all** suffix sums of
$nc_j-mw_j$. The resulting 64 orders agree individually with the
first calculation.

These are necessary conditions. The outer ranges are still possible.
There are **20 prior exclusions and 30 open lists** in the original
family, and 61 open lists overall. This computer-assisted argument
does not prove that the tuple is non-powerful.

## Replay from experiments

Use 64-bit Linux, GMP, C++17 and Python 3.11+.

~~~sh
set -eu
flags="-std=c++17 -O3 -march=native -fopenmp"
g++ $flags min14_balance143.cpp -lgmpxx -lgmp -o balance
g++ $flags min14_balance143_check.cpp -lgmpxx -lgmp -o control
OMP_NUM_THREADS=8 ./balance > first.csv
OMP_NUM_THREADS=8 ./control > second.csv
python3 -S -O min14_balance143.py first.csv second.csv
~~~

Without file arguments Python checks the archives and inequalities.
The gap requires one full interval sweep. The order analysis uses
the [previous computations](min14_gap143.md), including the original
long factorial calculation. Testing the inverses alone cannot verify
that the residues are those of the indicated factorials.
