# A simultaneous gap for the square and cube bases at d = 143

Write $S=14!+17!+24!+143!$, $D=959920164403200$, $Y=S/D$,
$C=30030$, $H=2^{44}$ and $T_j=\operatorname{rad}(S)^j/S$.
The new prime bound is $K=108H=1899956092796928$ for $Y$.
The proof below is computer-assisted and uses no abc assumption.
The powerfulness of $S$ is still open.

## Result

For **every** representation $S=U^2 V^3$ by positive integers and
every integer $j\ge2$, at least one of the following holds.

* $T_j$ lies outside $[1/2,2]$.
* $|U-V|>2.16\cdot10^{49}$.

This compares the bases. The [earlier joint gap](min14_jointgap143.md)
compares the powers $U^2$ and $V^3$.

More precisely, take any $Y=x^2y^3$, allowing common primes.
If $1/2\le T_j\le2$, the following alternatives apply to $r=x/y$.

| Index | Necessary condition |
|---|---|
| 3 | $r>8.71$ |
| 4 | $r<1/(9\cdot10^{16})$ or $r>57975132811$ |
| All other integers at least 2 | Impossible |

The [small-prime assignments](min14_sum143.md) give
$(U,V)=(3120x,462y)$ or $(390x,1848y)$. Thus $R=U/V$ is either
below $10^{-16}$ or above $1.838$. The function
$|R-1|^5/R^2$ decreases up to 1 and increases thereafter.
Using $|U-V|^5=S|R-1|^5/R^2$ at both endpoints gives the claimed gap.

## The factorial input

The original [long run](min14_long143.csv), including the archived
4H prefix and the 20H, 21H and 27H checks, enters through the
[30H](min14_six143.md) and [72H](min14_wheel143.md) records.
We continued both residue classes $s=1,5$ with

$$
 P_s(n)=\prod_{i=0}^{n-1}(6(12H+i)+s).
$$

The [progression records](min14_ratio143.csv) append 11 rows per class
with inverses. The first five rows for $s=1$ match the interrupted
run byte for byte. We used the completed rerun for all rows.
The [unit products](min14_ratio143_units.csv) continue the previous
unit product at $72H$ by multiplying both $P_s(n)$, indexed by
$72H+6n$. Each prime above $72H$ through this index occurs in one
of the two classes. The last six indices are $78,84,90,96,102,108$
times $H$.

Let $F_i=(iH)!$. By inclusion-exclusion on multiples of two and three,

$$
 F_{108}=F_{72}P_1(6H)P_5(6H)\,12^{6H}
 \frac{F_{54}F_{36}F_{12}}{F_{36}F_{24}F_{18}}.
$$

All factors in the denominator have checked inverses.
The [factorial archive](min14_ratio143_factorials.csv) extends the
entire 72H file by this one factorial and its inverse. The intermediate
unit products are not claimed as factorials. Our two reconstructions
use the interval from $30H$ and successive exact factorial endpoints
respectively. They share the C++ progression computations.

## A repeated-prime argument

The [small valuations](min14_sum143.md) give
$\operatorname{rad}(S)=C\operatorname{rad}(Y)$. Write
$g=C^3/D=65/2304$, $h=C^4/D=325325/384$ and

$$
 u=\frac{xy}{\operatorname{rad}(Y)}.
$$

The integer $u$ accounts for every occurrence of a prime in $xy$
after its first. Both $x,y$ exceed one since $Y$ is a nonsquare
modulo 8 and a noncube modulo 31. Every prime in them exceeds $K$.
Also $y$ is a multiple of the squarefree part of $Y$, which exceeds
[$L=1400\cdot10^{18}$](min14_order1400.md).

For $j=3$, the identity $T_3=gx/u^3$ gives
$17u^3<x<71u^3$. Hence $u\ne1$ since $x>K$.
If $u$ is composite then $u>K^2$ and
$Y>17^2K^{12}L^3$, which fails. Thus $u$ is prime.
If $u^2$ divides $y$, then $y/u^2$ still contains the squarefree
part of $Y$. Again $Y>17^2K^{12}L^3$. Therefore $y$ is squarefree.
As $x^5=Yr^3$,

$$
 r^3\ge\frac{u^{15}}{(2g)^5Y}>8.71^3.
$$

For coprime bases we now have $x=a u^2$ and $17u<a<71u$.
Here $a$ is prime. Indeed $17^2u^6 L^3<Y$ and
$71^6Y<17^2 K^{12}L^3$ imply $a<K^2$. The single repeated prime
in $xy$ has multiplicity two, so $a$ and $u$ are distinct.
This explains why only 234, 2334 and 23334 can occur in the canonical
family in this band. The weight bound permits at most three primes
in $y$.

For $j=4$, the [order check](min14_ratio143_orders.csv) leaves
35, 72, 227, 237, 273, 327, 372, 345, 354, 435 and 823.
When $y$ is squarefree, $d=\operatorname{rad}(Y)/y=x/u$
is integral. Substituting into $T_4$ gives

$$
 r^8=\frac{h^5d^{20}}{Y T_4^5}.
$$

For $d=1$ this gives $r<10^{-27}$. Otherwise $d>K$ gives
$r>57975132811$. The only assignment with nonsquarefree $y$
in these eleven orders is the second assignment of 823.
Write $Y=p^2q^3s^8$ with $s<p<q$. Here $x=ps$, $y=qs^2$,
$q>L$ and

$$
 r^{12}=(T_4/h)^5 Y/q^{20} < (9\cdot10^{16})^{-12}.
$$

Finally $T_2\le C^2/D<1/2$ for powerful $Y$. The
[complementary power bound](min14_wheel143.md) for 59 lists and
$C^{35}K^{30}>(2677107D)^7Y^2$ for 357 give **$T_5>2677107$**.
The sequence increases with the index.

## Scope and verification

The [checker](min14_ratio143.py) starts with all 420 previously
permitted orders, rechecks the increased prime floor and obtains
the same global counts of **60 lists and 420 orders**, including
**30 of the original 50 canonical lists and 199 canonical orders**.
For each interval the integer vertex comparisons agree with the
independent exponent and suffix bounds. The digits give the exponents
in increasing prime order.

| Interval | All orders at 72H | All orders at 108H | Canonical at 108H | Removed in this interval |
|---|---:|---:|---:|---|
| $1/2\le T_3\le2$ | 44 | 42 | 13 | 35223, 53223 |
| $1/2\le T_4\le2$ | 13 | 11 | 1 | 283, 553 |
| $0.095\le T_4\le850$ | 19 | 17 | 1 | 283, 553 |

The only canonical order in either fourth-power interval is 823.
The [direct comparison for 238](min14_wheel143.md) also gives this
with the new lower endpoint since $(0.095/h)^3K^{16}>Y$.
No interval condition is used in the global counts.

## Replay

First follow the [72H instructions](min14_wheel143.md), retaining
long.csv and the two directories named by r and w. From experiments,
using the same compiled driver and a fresh 72H run directory, run

    set -eu
    for s in 1 5
    do
      "$w/run" 6 "$s" 12 18 --small > "$w/small.6.$s.12.18"
      "$w/run" 6 "$s" 12 18 > "$w/x.6.$s.12.18"
    done
    python3 -SO min14_ratio143.py long.csv "$r" "$w"
    python3 -SO min14_ratio143_tests.py

Without arguments the first script uses only archives. The
[tests](min14_ratio143_tests.py) run the independent BigInt audit in
a temporary directory and test corrupted and incomplete records.
They also enumerate 437 allocations across the 420 orders and
check the exponents in the ratio identities prime by prime.
An inverse check on its own cannot establish which product was computed.
