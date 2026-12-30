# A prime bound and radical comparisons at d = 143

Let $S=14!+17!+24!+143!$, $D=959920164403200$, $Y=S/D$, $H=2^{44}$
and $K=72H=1266637395197952$. Every prime dividing $Y$ exceeds $K$.
This is a computer-assisted result for this sum. It uses no abc
assumption. Whether $S$ is powerful remains open.

## Checking the prime bound

Write $F_i=(iH)!$ and start with the [30H record](min14_six143.md).
For each $s$ in $\{1,5\}$ the [progression archive](min14_wheel143.csv)
gives residues and inverses modulo $Y$ for

$$
 P_s(n)=\prod_{j=0}^{n-1}(6(5H+j)+s).
$$

The [unit products](min14_wheel143_units.csv) are
$F_{30}P_1(n)P_5(n)$, indexed by $30H+6n$. Every prime up to that
index divides this product. Indeed each prime above $30H$ is coprime
to six and occurs in one of the progressions. The final index uses
$n=7H$. This argument also covers $66H$ without a factorial there.

For integral $6\le i\le12$ put $U_i=F_{30}P_1((i-5)H)P_5((i-5)H)$.
Reinserting multiples of two and three and removing the extra copy
of multiples of six gives

$$
 F_{6i}=U_i\,12^{(i-5)H}\frac{F_{3i}F_{2i}F_5}{F_{15}F_{10}F_i}.
$$

All denominators used have checked inverses. The [factorial archive](min14_wheel143_factorials.csv)
keeps the old file as an exact byte prefix, then adds residues and
inverses at $36,42,48,54,60,72$ times $H$. The last step uses $F_{36}$.
The formula for $F_{66}$ would need $F_{33}$, so that row is omitted.

The [driver](min14_wheel143.cpp) uses the original
[interpolation routine](min14_factorial143.cpp). Its samples at level
$d$ are products of $d$ successive terms starting at offset $di$,
polynomials of degree $d$ in $i$. Doubling multiplies the samples at
$2i$ and $2i+1$. Interpolation uses only checked invertible denominators.
The driver checks selected samples directly and checks every sample
in the smaller run. The smaller run uses $2^{18}$ in place of $H$.
The Python checker also multiplies the small streams and the first
65536 terms of each full stream directly. A modular inverse alone
cannot establish the identity of a product.

## Consequences for the original 50 lists

Use the [completed cubic bound and order table](min14_cubetail143.md)
and the [earlier lower bounds](min14_order1400.md). Write
$Y=\prod p_i^{e_i}$ in increasing prime order. The bound $K^{16}>Y$
limits the weight to 15. The [new enumeration](min14_wheel143_orders.py)
again tests all compositions of weight at most 15 with parts at
least two and gcd one, using the [non-power tests](min14_live143.md).
A rule $(m,r,h)$ for $Y=z^r u^m$ gives $p_i>h$ if $e_i\equiv r$
modulo $m$ and every other exponent is divisible by $m$. Carry the
largest applicable lower bound forward in prime order, starting at $K$.
Call the resulting bounds $h_i$. Reject a word if
$\prod h_i^{e_i}\ge Y$.

The [new table](min14_wheel143_orders.csv) retains exactly 60 lists and
420 orders overall. Of the original 50 canonical coprime square-cube
lists, 30 remain with 199 orders. The canonical criterion here is that
each exponent be divisible by two or three.

Let $C=30030$ and $T_j=\operatorname{rad}(S)^j/S$.
The [small valuations](min14_sum143.md) give
$\operatorname{rad}(S)=C\operatorname{rad}(Y)$.
In **every canonical case** $T_5>10^{39}$. In 28 of the 30 cases
$T_4>10^{24}$. Both inequalities follow by putting $M=\max e_i$ in

$$
 \operatorname{rad}(Y)^M=Y\prod p_i^{M-e_i}
 \ge Y\prod h_i^{M-e_i}.
$$

The other two cases imply a sharper order test. Write
$T=\operatorname{rad}(Y)^4/Y$, so $T_4=(325325/384)T$.

* In 239 write $Y=p^2 q^3 r^9$. Then $T=Y/(q^2 r^{14})<Y/K^{16}$,
  giving $T_4<8\cdot10^{-7}$.
* In 238 write $Y=p^2 q^3 r^8$. The squarefree part is $q>L=1400\cdot10^{18}$.
  If $0.823\le T_4\le850$, direct substitution gives
  $(p/r)^4=T^3 r^{16}/Y>1$ and $(p/q)^6=T^2 Y/q^{11}<1$.
  Thus $r<p<q$.

Consequently **823 is the only canonical order** throughout this
interval. The interval is a hypothesis, and does not remove 283 from
the global table.

## Bounds covering all families

If $S$ is powerful then **$T_5>470965$**. For 59 lists the same
complementary powers give $\operatorname{rad}(Y)^5/Y>8000000$.
In the last list, $Y=p^3 q^5 r^7$, this ratio is $(p/r)^2$.
We have $K^{15}(r/p)^7<Y$ and $K^{15}(p/r)^3<Y$ by replacing $r$
by $p$ or $p$ by $r$ in the product. The ratio lies strictly between
$1/54.02$ and $11032$. For the stated bound on $T_5$ use the finer
integer comparison $C^{35}K^{30}>(470965D)^7Y^2$.

Weight 15 occurs only for 357, 2337, 2355, 3345, 22335, 23334 and
222333. Each has exactly three odd exponents. Each prime is below
$1077K$ since its exponent is at least two and $Y<1077^2 K^{15}$.
In any representation $Y=x^2y^3$ the squarefree part divides $y$,
so $y>K^3$. Thus $x^2/y^3=Y/y^6<5.702\cdot10^{-40}$.
For $S=P Q$ with $P$ a square and $Q$ a cube, the two possible
[small-prime assignments](min14_sum143.md) give $Q=(v y)^3$ with
$v=462$ or $1848$, so $P/Q<5.629\cdot10^{-41}$ at this weight.

## Exact interval comparisons

Relax the logarithms of the primes to real numbers $x_i$ with
$x_i\ge\log h_i$, $x_i\le x_{i+1}$ and $\sum e_i x_i=\log Y$.
This compact polytope gives upper and lower bounds on $\sum x_i$.
At a vertex, group equal consecutive coordinates. At most one block
can be strictly above all its lower bounds, since two such blocks
could move in opposite directions while fixing the weighted sum.
Every fixed block takes the logarithm of its last lower bound.
For the free block of weight $e$ and length $l$, write $q$ for the
fixed contribution to $Y$ and $R$ for the product of the fixed prime
values. The radical raised to $e$ is then $R^e(Y/q)^l$. Enumerating
all contiguous partitions and free blocks includes the fully fixed
case by allowing equality. This proves the bounds using only integer
comparisons in the checker.

| Column | Interval | Orders at 30H | Orders at 72H | Canonical at 30H | Canonical at 72H |
|---|---|---:|---:|---:|---:|
| T3_half | $1/2\le T_3\le2$ | 56 | 44 | 18 | 13 |
| T3_band | $0.939\le T_3\le2$ | 53 | 44 | 16 | 13 |
| T4_wide | $0.823\le T_4\le850$ | 23 | 17 | 4 | 1 |
| T4_band | $0.939\le T_4\le847$ | 13 | 11 | 2 | 1 |

Both columns of counts use the same completed cubic bound. The
[tests](min14_wheel143_tests.py) also recover every decision by
the earlier exponent and suffix inequalities. Passing a comparison
does not imply existence of primes.

## Replay

Use the experiments directory on 64-bit Linux with GCC, GMP, Python
3.11+ and Node.js. Follow the [30H instructions](min14_six143.md)
first, retaining the original long.csv and the six raw streams in
the directory named by the shell variable r. Reproduce the
[cubic scan](min14_cubetail143.md) and other prior inputs for the
order claims. Run the large jobs sequentially.

    set -eu
    w=$(mktemp -d)
    g++ -std=c++17 -O3 -march=native min14_wheel143.cpp -lgmpxx -lgmp -o "$w/run"
    for s in 1 5
    do
      "$w/run" 6 "$s" 5 12 --small > "$w/small.6.$s.5.12"
      "$w/run" 6 "$s" 5 12 > "$w/x.6.$s.5.12"
    done
    python3 -SO min14_wheel143.py long.csv "$r" "$w"
    node min14_wheel143_audit.cjs
    python3 -SO min14_wheel143_orders.py
    python3 -SO min14_wheel143_tests.py

The [Python checker](min14_wheel143.py) compares the raw inputs
through all three stages. With no arguments it only checks the
archives. The [BigInt audit](min14_wheel143_audit.cjs) takes
quotients of consecutive cumulative products by modular division,
multiplies the two residues in reverse order and checks the factorial
identity between successive archived factorials. It shares the same
C++ products.
