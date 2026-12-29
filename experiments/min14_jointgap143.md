# A simultaneous gap for every perfect-power product at 143

Let $S=14!+17!+24!+143!$, $Y=S/959920164403200$ and
$F=S/(2^{11}3^5)$. Write $\rho_M=\operatorname{rad}(M)$ for the
product of all distinct prime divisors of $M$.

**Theorem.** For every factorization $M=P Q$ into two integer
perfect powers greater than one, and every integer $k\ge2$,

$$
 \max\left(1-\frac{\min(P,Q)}{\max(P,Q)},
              \left|\frac{\rho_M^k}{M}-1\right|\right)>\epsilon_M.
$$

The constants and a consequence are given below. If
$|\rho_M^k/M-1|\le\epsilon_M$ for even one $k$, then every such
factorization has $|P-Q|>G_M$, since $\epsilon_M\sqrt M>G_M$.

| $M$ | $\epsilon_M$ | $G_M$ |
| --- | ---: | ---: |
| $Y$ | $5.1\cdot10^{-9}$ | $10^{108}$ |
| $F$ | $1.4\cdot10^{-10}$ | $10^{111}$ |
| $S$ | $1.9\cdot10^{-10}$ | $10^{114}$ |

There is also a classification on a much wider range. Suppose
both $P/Q$ and $\rho_M^k/M$ lie in $[1/2,2]$. At the full sum $S$,
**17 orders** of the exponents of $Y$ remain. In the original
canonical family this leaves exactly five candidate orders out of
200, all with $k=3$.

| Exponent multiset | Orders by increasing prime in the canonical family at $S$ |
| --- | --- |
| $(2,3,4)$ | 423 |
| $(2,3,3,4)$ | 3342, 3423, 3432, 4332 |

These are necessary conditions. The two ratios need not lie in
this range. The [order table](min14_jointgap143_orders.csv) includes
all 50 historical canonical cases and 31 other open lists. The global
counts of 61 lists and 422 orders are unchanged. Powerful numbers
admit a square times cube representation, but the theorem alone
does not decide whether $S$ is powerful.

## Exhausting the exponents

Use the [fixed valuations](min14_sum143.md) and
[seven exponent pairs](min14_powerpairs143.md). Order the two exponents
as $m<n$ and write $Y=x^m y^n$. For $F,S$ the small valuations
force $(m,n)=(2,3)$. With $M=dY$, $P=(a x)^m$, $Q=(b y)^n$,
$c=\operatorname{rad}(d)$, we have $\rho_M=c\rho_Y$.

| Scale | $a$ | $b$ | $c$ | $d$ |
| --- | ---: | ---: | ---: | ---: |
| $Y$ | 1 | 1 | 1 | 1 |
| $F$ | 65 | 77 | 5005 | 1928851925 |
| $S_1$ | 3120 | 462 | 30030 | 959920164403200 |
| $S_2$ | 390 | 1848 | 30030 | 959920164403200 |

The last two rows are different assignments for the same $S$.
Use $K=27\cdot2^{44}$ from the [factorial record](min14_frontier143.md).
Since $Y$ is powerful under the product hypothesis and $Y\equiv3\bmod8$,
some exponent is at least three. Thus $\rho_M^2/M<1/K$.
The [radical lower bound](min14_radical143.md) gives
$\rho_Y^7>Y K^6$, so $\rho_Y^6/Y>(K^{36}/Y)^{1/7}>2$.
Also $c^6\ge d$. This leaves $k=3,4,5$.

## Testing both ratios together

Let $w_i$ be the exponent of the $i$th smallest prime $p_i$ in $Y$.
For every allocation $w_i=m f_i+n g_i$ with $f_i,g_i\ge0$, put
$z_i=m f_i-n g_i$, $R=P/Q$, $T=\rho_M^k/M$.
For integers $A,B,C$ set $u_i=A w_i+B z_i+C(k-w_i)$. Then

$$
 \prod_i p_i^{u_i}
 =Y^A (R b^3/a^2)^B(T d/c^k)^C
 \le Y^A (b^3/a^2)^B(d/c^k)^C 2^{|B|+|C|}.
$$

This uses $a=b=1$ for pairs other than $(2,3)$.
If all $u_i\ge0$, a lower bound is $\prod_i h_i^{u_i}$ with the
running maxima $h_i$ of the [prime floors](min14_order1400.md).
If all suffix sums of $u$ are nonnegative, another lower bound is
$K^{\sum_i u_i}$. To see this expand each prime using the successive
ratios $p_i/p_{i-1}$ with $p_0=K$. A strict contradiction between
either lower bound and the upper bound discards that allocation
in the indicated range.

To find small integer witnesses, take pairwise cross products of
the vectors $(w_i,z_i,k-w_i)$ or their suffix sums, adjoining the
two coordinate vectors for $B,C$. Divide by the gcd and try both
signs. The proof only uses successful inequalities. Exhaustiveness of
this search for witnesses is unnecessary. The [independent check](min14_jointgap143_tests.py)
regenerates all allocations from $m+n\le15$ and checks the four
corners of the ratio rectangle for every discarded case.

| Scale | Allocations per $k$ | Left at $k=3$ | Left at $k=4$ | Left at $k=5$ |
| --- | ---: | ---: | ---: | ---: |
| $Y$ | 512 | 28 | 14 | 0 |
| $F$ | 439 | 10 | 3 | 0 |
| $S_1$ | 439 | 9 | 3 | 0 |
| $S_2$ | 439 | 8 | 2 | 0 |

These 5487 comparisons count each order and base allocation
separately. At $S$ the union across both assignments has 14 orders
for $k=3$ and three for $k=4$. Only two surviving allocations have
$(m,n)\ne(2,3)$, both at $Y$ with $k=4$. They are treated at the end.

## Two divisors and the twelfth root

Now suppose both distances in the theorem are at most $\epsilon_M$.
Then $R,T$ each lie in $[1-\epsilon_M,1/(1-\epsilon_M)]$. For
$(m,n)=(2,3)$ the following identities apply.

| $k$ | Ratio | Divisor $j$ of $Y$ | Multiplier $s$ | Identity |
| --- | --- | --- | --- | --- |
| 3 | $R/T^4$ | $xy/\rho_Y$ | $ab/c$ | $R/T^4=(sj)^{12}/M$ |
| 4 | $R^2T^3$ | $\rho_Y/y$ | $c/b$ | $R^2T^3=(sj)^{12}/M$ |

In the first row $0\le f_i+g_i-1\le w_i$ proves divisibility.
In the second row $y$ must be squarefree. Otherwise $y>LK^2$
by applying the [squarefree bound](min14_order1400.md)
$L=1400\cdot10^{18}$ to $Y=y(xy)^2$. This gives
$R=a^2Y/(b^3y^6)<1/2$ at every scale.

Put $t=\lfloor M^{1/12}/s\rfloor$ and $E=(1-\epsilon_M)^5$.
For the half-widths below the [integer checker](min14_jointgap143.py)
verifies
$$
 (s(t-h))^{12}<EM,\qquad E(s(t+h+1))^{12}>M.
$$
Since the two ratios in the table lie in $[E,1/E]$ for the applicable
$k$, this forces $t-h<j\le t+h$.

| Scale | $s$ for $k=3$ | $h$ | $s$ for $k=4$ | $h$ |
| --- | ---: | ---: | ---: | ---: |
| $Y$ | 1 | $3\cdot2^{34}$ | 1 | $3\cdot2^{34}$ |
| $F$ | 1 | $2^{33}$ | 65 | $2^{31}$ |
| $S_1$ | 48 | $2^{31}$ | 65 | $2^{31}$ |
| $S_2$ | 24 | $2^{31}$ | $65/4$ | $2^{31}$ |

For $Y$ use the [earlier interval](min14_centers143.md).
For the other six intervals the [new driver](min14_jointgap143.cpp)
uses the same factorial interpolation in both directions. With
$\ell=t-h$, $r=t+h$ the shifts are $\ell$ and $Y-r-1$.
The reverse product has an even number of negative terms and covers
the suffix. At each width $d$ the algorithm multiplies the first
$d$ samples of the length-$d$ product polynomial for a total of
$d^2$ factors. The [38 records](min14_jointgap143.csv) give the
residues and inverses. Both directions agree on every complete
interval. Direct products check the first $2^{16}$ factors in both
directions. Thus no integer in any of the seven intervals shares a
prime with $Y$, contradicting $j\mid Y$ and $j>1$.

## The two remaining allocations

For 72 and 227 we have $Y=U^2 r^7$ with $r$ the seventh-power
prime. The exceptional $(2,5)$ allocation is $(Ur)^2 r^5$.
Here $R=T=Y/r^{10}$. With $g=\lfloor Y^{1/10}\rfloor$ the ratio
bounds force $g-10^{14}<r\le g+10^{14}$. Since
$Y=r(Ur^3)^2$, $r$ belongs to $Y$ times the unit squares modulo
8 and every odd prime through 599.

The [two sweeps](min14_tenth143.csv) start at the lower endpoint,
excluded. [Python](min14_tenth143.py) lifts 142560 positive classes
through 23 by modular inversion, then uses bit masks in increasing
order. [C++](min14_tenth143.cpp) adjoins translates through 29,
obtaining 1995840 classes. It uses Euler's criterion at odd primes
and reads each progression from the largest offset down. The counts
through 71, 113, 163 and 599 are 12187122, 10588, 39 and zero
respectively. This rules out the two allocations in the narrow range.

## Replay

Use the earlier arithmetic linked above. From experiments on 64-bit
Linux with GMP, GCC and Python 3.11 or later, run

    set -eu
    flags="-std=c++17 -O3 -march=native"
    g++ $flags min14_jointgap143.cpp -lgmpxx -lgmp -o scaled
    g++ $flags min14_tenth143.cpp -lgmpxx -lgmp -o tenth
    ./scaled > scaled.csv
    ./tenth > tenth.csv
    python3 -S -O min14_tenth143.py tenth.csv
    python3 -S -O min14_jointgap143.py long.csv scaled.csv tenth.csv
    python3 -S -O min14_jointgap143_tests.py

Here long.csv is the original C++ factorial output in long mode.
The joint checker can also be run without arguments to check archives
only. Inverse checks and archive comparisons cannot replace the
underlying product and sieve computations.
