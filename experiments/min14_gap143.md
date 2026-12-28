# Separation of the bases at d = 143

Put $Y=(14!+17!+24!+143!)/959920164403200$.
For **every** pair of positive integers satisfying $Y=x^2y^3$,

$$
|x-y|>10^{30}.
$$

This includes bases with a common prime. If there are two different
pairs, one has $x>10^{32}y$ and the other has $y>506869115x$.
There cannot be three such pairs.

The first result uses just the value of $Y$. The second uses older
certificates. An [order table](min14_order143.csv) below also refines
the [original 50 canonical lists](min14_cube6500_lists.csv). The count
of unresolved lists stays at 61 overall and 30 in that family.
None of these bounds settles powerfulness at 143.

## A weighted sum close to its minimum

For $Y=x^m y^n$, let $k=m+n$, $W=mx+ny$, $d=x-y$,
$T=k^kY$ and $z=\lfloor T^{1/k}\rfloor$. We have

$$
T=(W+nd)^m(W-md)^n.
$$

By the arithmetic-geometric mean inequality $W^k\ge T$.
We verify $z^k<T<(z+1)^k$ in every case. Write $h=W-z\ge1$.
For $(m,n)=(2,3)$ the exact expansion gives

$$
W^5-3125Y=d^2(15W^3-10W^2d-60Wd^2+72d^3).
$$

The cancellation of the linear term makes the search interval for
$h$ much smaller than the range of $d$. In general, let $c_j$ be the
coefficients of $(1+nt)^m(1-mt)^n$. Then $c_1=0$ and if $|d|\le R$,

$$
 W^2-\frac{T}{W^{k-2}}
 \le\sum_{j=2}^k |c_j| R^j z^{2-j}.
$$

The left side is strictly increasing for $W>0$. Put
$H=21\cdot 10^{12}$ and $V=z+H$. For each $R$ below the
[integer calculation](min14_gap143.py) checks

$$
 (V^k-T)z^{k-2}> V^{k-2}\sum_{j=2}^k |c_j| R^j z^{k-j}.
$$

Thus $|d|\le R$ implies $1\le h<H$. We sieve the **inclusive**
interval $1\le h\le H$.

## A local test for each offset

Use the moduli 256, 81, 125, 49 and every prime from 11 through 599.
For each modulus $q$, the value $Y$ is a unit. As $\gcd(m,n)=1$,
choose $mu+nv=1$. The complete set of allowed offsets modulo $q$ is

$$
\left\{mY^u t^n+nY^v t^{-m}-z\bmod q:
       t\in(\mathbb Z/q\mathbb Z)^\times\right\}.
$$

In fact $(x,y)=(Y^ut^n,Y^vt^{-m})$ satisfies the product equation
modulo $q$, and $t=x^v y^{-u}$ recovers any local pair.

The [two full runs](min14_gap143.csv) agree on the roots and counts.
Each row proves $|x-y|>R$. The columns count offsets surviving all
the tests up to the indicated prime, including the four prime powers.

| $(m,n)$ | $R$ | Through 97 | Through 157 | Through 599 |
| --- | ---: | ---: | ---: | ---: |
| (2,3) | $10^{30}$ | 1470871 | 6231 | 0 |
| (2,5) | $2\cdot10^{23}$ | 1059389 | 5637 | 0 |
| (2,7) | $4\cdot10^{19}$ | 439539 | 1674 | 0 |
| (3,4) | $2\cdot10^{23}$ | 2493190 | 9630 | 0 |
| (3,5) | $16\cdot10^{20}$ | 66420 | 228 | 0 |
| (3,7) | $18\cdot10^{17}$ | 558866 | 1986 | 0 |
| (4,5) | $36\cdot10^{18}$ | 2669157 | 13602 | 0 |

These are all seven [remaining exponent pairs](min14_powerpairs143.md)
with $2\le m<n$. For (3,7) the [earlier one-sided bound](min14_radical143.md)
is stronger. The weighted-sum calculation also proves $mx+ny>z+H$
unconditionally in all seven cases.

* Python uses the unit parametrization and lifts residues by modular
  inversion to representatives $1\le r\le P=256\cdot81\cdot125\cdot49\cdot11$.
  Bit $j$ is $r+jP$. With $H=fP+s$, start with $f+1$ bits if $r\le s$
  and $f$ otherwise. Each further modulus through 97 contributes a
  repeated block of bits of period $q$. Test surviving offsets individually.
* [C++](min14_gap143.cpp) enumerates all residue pairs directly and
  constructs the CRT classes by adjoining translates, including modulus 13.
  It uses $0\le r<B=13P$ and descends from the largest representative
  at most $H$ in blocks of 64. The exact number of positive offsets
  in a class is $\lfloor(H-r)/B\rfloor+\mathbf 1_{r\ne0}$. Both runs
  count the same intermediate offsets through 11, 97 and 157.

## Why two representations must be far apart

Set $K=27\cdot2^{44}$, $L=446\cdot10^{18}$ and $Z=6500\cdot10^{18}$.
Use the [factorial bound](min14_frontier143.md) on every prime of $Y$,
the [squarefree bound](min14_powerpairs143.md) and the
[cubic bound](min14_cube6500.md).

If a square-cube representation exists, write uniquely
$Y=a^2 b^3 w^6$ with $a$ cube-free and $b$ squarefree.
At a prime of exponent $e$, take $j=e\bmod2$ and then
$i=((e-3j)/2)\bmod3$. These are the exponents in $b$ and $a$.
The rest is a nonnegative multiple of six, since $e\ne1$.
No coprimality condition is imposed. Trading three units of the
square-base exponent for two of the cube-base exponent independently
at each prime gives precisely

$$
(x,y)=\big(a t^3,\ b(w/t)^2\big),\qquad t\mid w,\quad t>0.
$$

The endpoints give $a>Z$ and $b>L$. As $Z^2 L^3 w^6<Y$,

$$
w\le1484731239871054494909<K^2.
$$

Every prime of $w$ exceeds $K$, so either $w=1$ or $w$ is a prime $r$.
In the latter case $t=r$ gives

$$
 (x/y)^3=x^5/Y>(ZK^3)^5/Y>159845594714484281272661499483874^3,
$$

and $t=1$ gives

$$
 (y/x)^2=y^5/Y>(LK^2)^5/Y>506869115^2.
$$

This proof does not enumerate lists. As a check, exactly six of the
61 lists admit two assignments, with codes 236, 238, 239, 2236, 2336
and 256. The other 55 admit one.

## Exponents in increasing prime order

Write one digit per exponent, in order of **increasing prime**.
For example 392 means $p^3q^9r^2$ with $p<q<r$.
The first column of the [table](min14_order143.csv) instead sorts the
digits numerically to name the multiset. All entries are at most 9.

For a word $(e_1,\ldots,e_s)$, let $h_i$ be the known strict floor for
the prime at position $i$. Start with $K$. If $e_i\bmod d=t$ and all
other exponents are divisible by $d$, we have $Y=p_i^t u^d$.
Use the maximum of the [available floors](min14_cube6500.py)
for such $(d,t)$. Then $p_i>H_i=\max_{j\le i}h_j$. Reject the order when

$$
\prod_i H_i^{e_i}\ge Y.
$$

This is exact for the relaxation to increasing positive real variables
with these lower bounds. When the product is smaller, taking
$p_i=H_i\lambda^i$ with a suitable $\lambda>1$ gives equality to $Y$.
It implies nothing about existence of a prime solution in a remaining order.

| Scope | Multisets | Orders | Rejected | Remaining |
| --- | ---: | ---: | ---: | ---: |
| All | 61 | 511 | 79 | 432 |
| Coprime square-cube family | 30 | 265 | 60 | 205 |

The only lists with a unique remaining order give 73, 22225, 3334
and 33332. For the last two, the prime of exponent 4 or 2 respectively
must be the largest. The counts include consequences of older bounds.
They do not add 79 exclusions to the list of multisets.

The [checker](min14_order143.py) also generates all ordered
compositions of weight at most 15 with parts at least two and gcd one.
It uses the gcd of the other exponents to select tests and divides
a budget of $Y-1$ successively. Both enumerations agree word for word.

## Replay from experiments

Use Python 3.11+ and 64-bit Linux with GMP.

~~~sh
g++ -std=c++17 -O3 -march=native min14_gap143.cpp -lgmpxx -lgmp -o gap143
./gap143 > gap-replay.csv
python3 -S -O min14_gap143_tests.py
python3 -S -O min14_gap143.py gap-replay.csv
python3 -S -O min14_order143.py
~~~

The Python sieve redoes the full computation even without a file
argument. The [controls](min14_gap143_tests.py) check selected local
sets directly, mask boundaries and synthetic endpoints. The order
checker verifies earlier archives and deductions. For a full replay
of its inputs follow the [previous instructions](min14_cube6500.md),
including the original factorial computation. This note gives
computer-assisted arguments without a Lean formalization.
