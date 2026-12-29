# Fourth powers and the two bases at 143

Let $S=14!+17!+24!+143!$, $D=959920164403200$,
$Y=S/D$, $F=S/(2^{11}3^5)$ and $\rho=\operatorname{rad}(Y)$.
Use the [small valuations](min14_sum143.md). In particular $Y$ is
coprime to $D$ and $Y,F,S$ are powerful together.

For every positive integer $x$ with $x^2\mid Y$ we obtain

$$
 |Y-x^4|>10^{183},\qquad |F-(5005x)^4|>10^{190},\qquad
 |S-(30030x)^4|>10^{195}.
$$

If $Y$ is powerful we can take $x=\rho$. Then the three fourth
powers are those of the respective radicals. Two more restrictions
concern $T=\rho^4/Y$.

* Among the [original 50 canonical lists](min14_cube6500_lists.csv),
  $0.182\le T\le1.004$ forces the single order **823** out of the
  200 remaining orders. Both possible square-cube decompositions
  in this case are very far from balance.
* Across all 61 open lists, $|T-1|\le10^{-23}$ leaves three orders,
  **273, 372 and 823**. If also $Y=u^2v^3$ with
  $10^{-17}\le u^2/v^3\le167$, only **273 and 372** remain.

An order gives the exponents in order of increasing prime.
The [table](min14_trace143_orders.csv) keeps the earlier decisions
on all 50 lists and includes the other 31 open lists. Blank band
columns mean no order in that range. There is no assumption that the
ratios are in the indicated ranges. The global totals remain 61 lists
and 422 orders. These results do not decide powerfulness at 143.

## A short argument for the canonical family

Use $K=27\cdot2^{44}$ and $L=1400\cdot10^{18}$ from the
[factorial and square-class checks](min14_order1400.md).
The [previous fourth-power split](min14_rad3.md) puts 28 lists
above $T=1800\cdot10^{18}$ and 239 below $1/167$.
In the one remaining list write $Y=p^2 q^3 r^8$. Then $q>L$,
$r>K$ and

$$
 T=p^2q/r^4,\qquad
 (p/r)^4=T^3r^{16}/Y,\qquad (p/q)^6=T^2Y/q^{11}.
$$

At the lower end $0.182^3 K^{16}>Y$ and at the upper end
$1.004^2Y<L^{11}$. Thus $r<p<q$. Even $p>3.58r$ follows if
$T\ge0.996$ in this band.

For $Y=u^2v^3$ the exponent eight admits just two assignments,
giving $(u,v)=(pr^4,q)$ or $(pr,qr^2)$. For the first,
$u^2/v^3=u^4/Y>K^{20}/Y>10^{60}$. For the second,
$u^2/v^3=T/q^4<10^{-84}$. In particular no canonical case in
this band has comparable contributions.

## A joint gap without enumerating orders

For any $Y=u^2v^3$ put $R=u^2/v^3$. If $v$ is squarefree then

$$
 T^3R^2=\frac{(\rho/v)^{12}}{Y},\qquad
 |T^3R^2-1|>2.556\cdot10^{-8}.
$$

Indeed $\rho/v$ is an integer dividing $Y$. Put
$t=\lfloor Y^{1/12}\rfloor=24190408226032532129$ and $h=3\cdot2^{34}$.
By the [translated products](min14_centers143.md), no divisor of $Y$
lies in $(t-h,t+h]$. The twelfth powers of $t-h$ and $t+h+1$ lie
strictly beyond the stated relative gap on opposite sides.

If $v$ is not squarefree then $v>LK^2$ by taking its squarefree
part in $Y=v(uv)^2$, so $R=Y/v^6<10^{-17}$. Consequently for
**every** representation, with no coprimality requirement,

$$
 \max(|T-1|,|R-1|)>5.1\cdot10^{-9}.
$$

Otherwise $T^3R^2$ would lie between $(1-5.1\cdot10^{-9})^5$
and $(1+5.1\cdot10^{-9})^5$, contradicting the gap.

## A sum of two complementary divisors

The absolute fourth-power gaps at the top require only the fixed
integers and the following scans. Write $M=dY$, $c=\operatorname{rad}(d)$,
$e=d/c^2$, $g=\gcd(c^2,e)$ and $w=Y/x^2$. Use the integer

$$
 W=(c^2 x^2+e w)/g,\qquad z=\lfloor 2\sqrt M/g\rfloor .
$$

Both summands before division multiply to $M$. The integer checks
give $gz<2\sqrt M<g(z+1)$, hence $W>z$. If $|M-(cx)^4|\le G$ then

$$
 g^2W^2-4M=(c^2x^2-ew)^2
 =\frac{((cx)^4-M)^2}{(cx)^4}\le\frac{G^2}{M-G}
 <g^2(2z+1)H.
$$

This excludes $W\ge z+H+1$. It remains to sieve the positive integers
$h=W-z$ through $H$, including the endpoint.

| $M$ | $c$ | $g$ | $G$ | $H$ | Through 47 | Through 103 | Through 163 | Through 599 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $Y$ | 1 | 1 | $10^{183}$ | $10^{17}$ | 127980888 | 969 | 0 | 0 |
| $F$ | 5005 | 77 | $10^{190}$ | $10^{15}$ | 44619968 | 171 | 0 | 0 |
| $S$ | 30030 | 2772 | $10^{195}$ | $10^{15}$ | 92952007 | 1332 | 0 | 0 |

Use every prime through 599, replacing 2, 3, 5 respectively by
16, 9, 25 for $Y$, 16, 3, 5 for $F$ and 8, 3, 5 for $S$.
Each modulus $m$ is coprime to $Y$. Necessarily

$$
 h\equiv (c^2/g)i^2+(e/g)Y i^{-2}-z\bmod m,\qquad i\in(\mathbb Z/m)^\times .
$$

The [Python sweep](min14_trace143.py) lifts these sets by modular
inversion to representatives $1\le r\le P$ for a product of moduli
through 47. It tests $r+jP$ from $j=0$ with $\lfloor H/P\rfloor$
bits plus one when $r\le H\bmod P$. The [C++ sweep](min14_trace143.cpp)
enumerates $i^2w=Y\bmod m$ directly. It changes the last CRT modulus
from 41 to 43 for $Y$ and from 47 to 13 for $F,S$. It adjoins
translates with $0\le r<P$ and visits the $\lfloor(H-r)/P\rfloor+
\mathbf1_{r\ne0}$ positive offsets in descending blocks of 64.
Both runs give the [same records](min14_trace143.csv).

## Ordered comparisons at three scales

For powerful $Y$ use $T_M=(c\rho)^4/M$ and write $a/b=c^4/d$ in
lowest terms. The three fractions are $1,325325,325325/384$.
The band is $0.182\le T_M\le1.004$. Narrow means
$|T_M-1|\le1/N$, with $N=10^{23}$ for $Y$ and $10^{33}$ for $F,S$.

| Scale | Band orders | Canonical in band | Narrow orders | Canonical in narrow |
| --- | ---: | --- | ---: | --- |
| $Y$ | 17 | 823 | 3 | 823 |
| $F,S$ separately | 17 | 283, 823, 392, 932 | 10 | 283, 823, 392, 932 |

For an order with primes $p_i$ and exponents $w_i$, apply the
[previous floors](min14_order1400.md) with running maxima $h_i$.
For integers $A,B>0$ put $u_i=B-Aw_i$. Then

$$
 T_M^B=(c^4/M)^B Y^{4A}\left(\prod p_i^{u_i}\right)^4 .
$$

Try $(A,B)=(1,w_j)$ at every position. If all $u_i$ are nonnegative,
substitution of $h_i$ gives a lower bound, and nonpositive gives an
upper bound. Next take $A$ the length of each suffix and $B$ its
weight. Use $p_0=K$ and expand the product as $K^{\sum u_i}$
times the product of $p_i/p_{i-1}$ raised to the suffix sums of $u$.
Now apply the same sign test to those sums.

The [independent check](min14_trace143_tests.py) closes the strict
bounds in logarithmic coordinates. Each vertex consists of consecutive
blocks of equal coordinates. At most one block can be free of a tight
floor, since otherwise two blocks can be perturbed in opposite directions
preserving the weighted sum. Enumerate the cuts, fix all but one
block at their running floors and solve for the remaining block by
the product constraint. All comparisons use integer powers. This
bounded polytope gives the same band decisions for all 422 orders.

## Narrowing the band

* In 27 and 227 let $r$ have exponent 7. Then $T_M=aY/(br^{10})$.
  For $t=\lfloor(aY/b)^{1/10}\rfloor$ we check
  $(N+1)bt^{10}<NaY<(N-1)b(t+1)^{10}$.
* In 35, 345 and 355 let $P,Q$ be the products of primes of exponents
  3 and 5 respectively. Then $T_M=aP/(bQ)$, $Y\ge P^3Q^5$.
  As the primes exceed $K$ and are distinct, $aP\ne bQ$. A narrow
  ratio implies $bQ\ge N$ and $aP\ge N-1$. For $F,S$ this contradicts
  $(N-1)^3N^5>Ya^3 b^5$. For $Y$ only 35 and 345 reach the band.
  In 345 the fourth-power prime gives $Y>K^4P^3Q^5$, again impossible.
* In 35 at scale $Y$, $Q\le2\cdot10^{29}$ follows from
  $Y=P^3Q^5\ge(1-1/N)^3Q^8$. Thus $|P-Q|\le B=2\cdot10^6$.
  Put $W=3P+5Q$, $z=\lfloor8Y^{1/8}\rfloor$. AM-GM gives $W\ge z+1$.
  Expanding $(W+5(P-Q))^3(W-3(P-Q))^5=8^8Y$ cancels the linear term.
  Hence $W^8-8^8Y\le\sum_{j=2}^8\binom8j(5B)^j W^{8-j}$.
  After division by $W^6$ the left side increases and the right side
  is nonincreasing. The strict reverse inequality holds at $z+1$.
* In 237 at scale $Y$ write $Y=p^2q^3r^7$. Then $T=p^2q/r^3$
  and $Y=Tq^2r^{10}$. The narrow condition implies $r<N$ since
  $(N-1)K^2N^9>Y$. If $p,q$ are both smaller or both larger than $r$,
  then $|T-1|\ge1/r$. Thus $r$ must be the middle prime.

The [checker](min14_trace143_orders.py) intersects the result with
the previous 60 balanced orders. In the band at $Y$ only 237 and
345 remain as lists in that intersection. The narrow test leaves
273 and 372.

## Replay

From the experiments directory with 64-bit Linux, GMP and Python 3.11
or later, reproduce the linked earlier certificates for the ordered
and joint comparisons. For the new sweeps and integer checks run

    set -eu
    g++ -std=c++17 -O3 -fopenmp min14_trace143.cpp -lgmpxx -lgmp -o trace
    ./trace > control.csv
    python3 -S -O min14_trace143.py control.csv
    python3 -S -O min14_trace143_orders.py
    python3 -S -O min14_trace143_tests.py

The order checker also accepts the original C++ factorial long output
as its one argument for exact comparison. Its archive checks alone
do not recompute the earlier C++ products or sieves.
