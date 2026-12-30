# A gap for the largest prime at d = 143

Let $S=14!+17!+24!+143!$, $D=959920164403200$, $Y=S/D$,
$H=2^{44}$ and $K=144H=2533274790395904$.
Every prime dividing $Y$ exceeds $K$. Denote the largest such prime by
$P$. The new factorial gives the following valuation-one criterion,
without an abc assumption.

$$
 15063442212808266<P\le41167198360928285
 \quad\Longrightarrow\quad v_P(S)=1.
$$

**The location of $P$ is unknown.** This criterion does not settle
the powerfulness of $S$.

## A dichotomy and its consequences

Let $w=\Omega(Y)$ count primes with multiplicity. We have
$K^{15}<Y<36K^{15}<K^{16}$, so $w\le15$. Set

$$
 B=\lfloor Y^{1/14}\rfloor=41167198360928285,\qquad
 A=\lfloor\sqrt{Y/K^{13}}\rfloor=15063442212808266.
$$

If $P\le B$, then $P^{14}<Y$, hence $w=15$. Any $p^2\mid Y$
then satisfies $p^2K^{13}<Y$. This proves $p\le A$ and proves the
criterion since $P$ does not divide $D$. In fact at most one prime
can exceed $A$ in this case, by the same argument with the product
of two different primes. Among the new unit endpoints the first
giving $A<B$ with its own prime bound is $126H$.

If $S$ is powerful, so is $Y$ by the [small valuations](min14_sum143.md).
Then either

* $P\le A<6K$ and $w=15$, or
* $P>B>16K$ and $w\le14$.

In the first case every prime of exponent at least three is at most
$\lfloor(Y/K^{12})^{1/3}\rfloor=8314642565378690$. The
[table](min14_peak143_orders.csv) gives exactly seven candidate lists
in this case, with 112 orders. They are 222333, 23334, 22335, 2337,
2355, 3345 and 357. Only **222333 and 23334** belong to the original
50 canonical coprime square-cube lists, with 40 orders between them.

In every $Y=x^2y^3$ in this case we have $\Omega(x)=\Omega(y)=3$
and $y$ squarefree. Each list has three odd exponents and all
exponents are in $\{2,3,4,5,7\}$, so each odd exponent contributes
one prime to $y$ and the even exponents contribute none. Consequently

$$
 1/4 < (K^{15}/Y)^{1/3}<x/y<(Y/K^{15})^{1/2}<5.95.
$$

The second case has 53 candidate lists and 308 orders, including
28 canonical lists and 159 canonical orders. Neither case is
excluded. The global counts remain 60 lists and 420 orders,
including 30 of the original 50 lists with 199 orders.

## A direct restriction on the two bases

Write $T_j=\operatorname{rad}(S)^j/S$, $C=30030$,
$g=C^3/D=65/2304$ and $h=C^4/D=325325/384$.
Suppose $Y=x^2y^3$ and

$$
 0.168\le T_3\le234.5.
$$

We first derive the lists directly from the two bases. This argument
does not need the order table. Let $a=0.168/g$, $b=234.5/g$ and
$u=xy/\operatorname{rad}(Y)$. As in the [108H proof](min14_ratio143.md),
$T_3=gx/u^3$. Both bases exceed one by the non-power tests. The
[squarefree bound](min14_order1400.md) implies $y>L=1400\cdot10^{18}$.

* $a u^3\le x\le b u^3$. Since $x>K>b$, we have $u>1$.
  A composite $u$ would imply $Y>a^2 K^{12} L^3>Y$.
  Thus $u$ is a prime, accounting for exactly one repeated occurrence
  in $xy$. If $u^2\mid y$, then $y/u^2>L$ by the same squarefree
  bound, again impossible by this inequality.
* Hence $y$ is squarefree. Also $y<K^3$, since $a^2K^{15}>Y$.
  Thus $y$ has one or two prime factors.
* If $x,y$ are coprime, $x=c u^2$ with $a u\le c\le b u$.
  Now $c^6\le b^4 x^2<b^4 Y/L^3<K^{12}$. Since $c>1$, it must
  be prime. The only lists are **234 and 2334**.
* Otherwise $x=c u$, $y=d u$ with $d=1$ or a prime and $c$ squarefree
  and coprime to $du$. Here $c\ge a u^2>1$. From $c\le b u^2$ and
  $Y=c^2d^3u^5$ we get $c^9 d^6\le b^5Y^2<K^{33}$. Thus $c$ has at
  most three prime factors if $d=1$, and at most two if $d$ is prime.
  This gives 25, 225, 2225, 235 and 2235.

The two endpoint tests $a^2 K^{15}>Y$ and $b^4 Y<K^{12}L^3$
explain the chosen interval. Both use only integer comparisons after
clearing the fixed denominators.

## Ordered comparisons and a simultaneous gap

For **either** $[0.168,234.5]$ **or** $[1/2,2]$, the same ordered
words remain under the comparisons at $144H$. The digits give
exponents in increasing prime order. The intervals are hypotheses
only in this part and the preceding two-base argument.

| Condition | Orders at 108H | Orders at 144H | Canonical at 108H | Canonical at 144H |
|---|---:|---:|---:|---:|
| $0.168\le T_3\le234.5$ | 45 | 23 | 14 | 9 |
| $1/2\le T_3\le2$ | 42 | 23 | 13 | 9 |
| $0.168\le T_4\le234.5$ | 11 | 11 | 1 | 1 |
| $1/2\le T_4\le2$ | 11 | 11 | 1 | 1 |

The canonical third-power orders are 342, 423, 432, 3342, 3423, 3432,
4233, 4323 and 4332. Only 823 remains at the fourth power.
The [integer checker](min14_peak143.py) compares the
[vertex and suffix bounds](min14_wheel143.md) on every order.
The [tests](min14_peak143_tests.py) check all 437 assignments
of exponents to bases, including common primes.

For every integer $j\ge2$ the following implications hold for all
representations $S=U^2V^3$.

| Hypothesis | Necessary gap |
|---|---:|
| $0.168\le T_j\le234.5$ | $|U-V|>7.73\cdot10^{48}$ |
| $1/2\le T_j\le2$ | $|U-V|>9.78\cdot10^{49}$ |

Indeed $T_2\le C^2/D$ and the [fifth-power comparison](min14_wheel143.md)
gives $T_5>9185812$ using $C^{35}K^{30}>(9185812D)^7Y^2$ in 357.
Thus only $j=3,4$ need consideration.
For $j=3$ the identity $(x/y)^3=x^5/Y$ gives $x/y>5.96$ in the
wider interval and $x/y>36.7$ in the narrower one.
For $j=4$ the eleven orders are the same as in the
[108H comparison](min14_ratio143.md). If $y$ is squarefree, put
$d=\operatorname{rad}(Y)/y$. Then $(x/y)^8=(h/T_4)^5d^{20}/Y$.
For $d=1$ this gives $x/y<10^{-16}$, and for $d>K$ we get
$x/y>6\cdot10^9$. For the only nonsquarefree assignment, the
second one in 823, $(x/y)^{12}<(234.5/h)^5 Y/L^{20}<10^{-192}$.

In the two possible lifts $U/V$ is $3120/462$ or $390/1848$ times
$x/y$. Substitute the endpoints just proved in
$|U-V|^5=S|U/V-1|^5/(U/V)^2$, which decreases up to ratio one and
increases thereafter. This proves both gaps. In particular, neither
radical interval is possible in the $w=15$ case by the bounds on $x/y$.

## Checking the prime bound

The [progressions](min14_peak143.csv) continue the [108H run](min14_ratio143.md)
with $P_s(n)=\prod_{i=0}^{n-1}(6(18H+i)+s)$ for $s=1,5$.
The first four new rows for $s=1$ match the interrupted output.
The new [unit products](min14_peak143_units.csv) multiply the old
108H unit product by both streams, indexed by $108H+6n$.
All primes above $108H$ through each endpoint occur among those terms.
Each row includes its inverse. The six whole-block endpoints are
$114,120,126,132,138,144$ times $H$.

Writing $F_i=(iH)!$, inclusion-exclusion for multiples of two and
three gives

$$
 F_{144}=F_{108}P_1(6H)P_5(6H)\,12^{6H}
 \frac{F_{72}F_{48}F_{18}}{F_{54}F_{36}F_{24}}.
$$

The [factorial archive](min14_peak143_factorials.csv) includes the
complete 108H byte prefix and adds this exact factorial residue and
its inverse. The five earlier whole-block unit products are not
labelled as factorials.

First reproduce the prior computations in the
[108H instructions](min14_ratio143.md), keeping long.csv and the
directories named by r and w. From experiments run

    set -eu
    for s in 1 5
    do
      "$w/run" 6 "$s" 18 24 --small > "$w/small.6.$s.18.24"
      "$w/run" 6 "$s" 18 24 > "$w/x.6.$s.18.24"
    done
    python3 -SO min14_peak143.py long.csv "$r" "$w"
    python3 -SO min14_peak143_tests.py

The first script without arguments checks archives only. The second
uses Node.js BigInt to reconstruct the unit and factorial records
from the same C++ products in a different order, then tests damaged
records. The inverses alone cannot establish which products were computed.
