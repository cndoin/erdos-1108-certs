# Mixed prime orders at one cut

**Paper argument for review using [rational abc](MULTIPLE_GAPS.md#2-the-higher-abc-input).**
The [Lean file](../spectral/MixedCut.lean) verifies the four local bounds
at primes through the cut index and their strict coefficient estimates.
The application of abc and the prime number theorem is on paper.

## 1. Four finiteness results

Let $F$ be a sum of distinct positive-index factorials with maximum
$N$. Cut between two consecutive selected indices into a lower sum
$A$ and an upper sum $B$ beginning with $n!$, both nonempty.
Call a positive integer $q$-full if all its positive prime orders
are at least $q$. Powerful means 2-full.

Only finitely many such sums have a cut with $A$ powerful and
one of these combinations.

| Row | Total $F$ | Upper sum $B$ |
|---|---|---|
| 1 | 3-full | 4-full |
| 2 | 5-full | 3-full |
| 3 | perfect cube | 3-full |
| 4 | 3-full | perfect cube |

Neither block has a prescribed length. In particular a cube with
a powerful prefix and a 3-full remaining suffix can occur only
finitely often. The argument leaves unrestricted cubes open.

## 2. Local version

Use $M=n!$, $g=\gcd(F,M)$, $V=\log(F/g)$ and $G=\log(MF/(AB))$.
Write $P$ for the product of primes above $n$ not dividing $F$
that occur exactly once in $AB$. For each prime let
$j=v_p(M), b=v_p(B), e=v_p(F)$. For large enough $N$ we claim
$$
                 \log P\ge G+n/200+V/5000.                              \tag{1}
$$
Here $A$ need satisfy no extra condition and the following local
conditions on $B,F$ suffice, imposed for all primes in the indicated
ranges in any one row.

| Row | At $j=0$ | On $b$ for $j>0$ | On $e$ for $j>0$ |
|---|---|---|---|
| 1 | $e=0$ or $e\ge3$ | $b\ge4$ if $j\le2$ | none |
| 2 | $e=0$ or $e\ge4$ | $b\ge3$ | $e=0$ or $e\ge5$ if $j\le3$ |
| 3 | $e=0$ or $e\ge3$ | $b\ge3$ | $3\mid e$ if $j\le5$ |
| 4 | $e=0$ or $e\ge3$ | $3\mid b$ if $j\le13$ | $e=0$ or $e\ge3$ if $j\le3$ |

In Section 1 both blocks are powerful, so $P=1$. As $0<A<M$,
$G>0$, giving the claimed finiteness from (1).

## 3. Weights in the primitive triple

Use the [identity and abc inequality](BALANCE.md#2-count-the-radical-only-after-reducing-the-triple)
with $U=\operatorname{lcm}(A,B,F)$, $u=v_p(U)$ and $\chi$ the
indicator of a prime in the primitive radical. In particular
$\chi=0$ exactly for $b=e=u$. Take $t=c/D$ from this table.
The list gives $D f(j)$ starting at $j=1$, and the tail is the
constant value of $D f(j)$ after the list.

| Row | $t$ | List | Tail | $\kappa$ |
|---|---|---|---|---|
| 1 | $1/3$ | $10,7$ | $0$ | $37/18$ |
| 2 | $2/5$ | $16,11,6$ | $0$ | $31/15$ |
| 3 | $1/3$ | $9,6,3,1,2$ | $1$ | $181/90$ |
| 4 | $1/4$ | $11,7,3,9,5,1,9,5,1,9,5,1,9$ | $1$ | $72481/36036$ |

For $j>0$ the local estimate is
$$
       u-j+t(b-e)+2{\bf1}_{b=e=u}\ge f(j).                            \tag{2}
$$
To see how the weights arise, start with $b-j$. When $e<b$ add
at least $t(b-e)$, when $e>b$ add at least $(1-t)(e-b)$, and
at equality add at least 1 since $u>b$ or the prime disappears.
Thus, for example, in row 4 when $j\le3$ and $b=3$ the additional
cost is at least $3/4$. This uses the exclusion of $e=1,2$ there.
For $4\le j\le13$, the next multiple of three is the first allowed
$b$ and the additional cost is at least $1/4$. All four inequalities
in (2) hold for unbounded orders by the Lean checks.

For $j=0$ we have $u+t(b-e)+{\bf1}_{p\mid P}\ge2\chi$.
Indeed a positive $e$ pays at least $(1-t)e\ge2$. With $e=0$
the case $u=1$ is paid for by $P$ and $u=0$ implies $\chi=0$.

Multiply by $\log p$ and sum. As in the [balance argument](BALANCE.md#4-summation-and-strict-slack),
abc applied to the reduced triple gives
$$
 \log P\ge G+t\log(F/B)+
       \sum_{p\le n}f(v_p(M))\log p
       -2\vartheta(n)-\epsilon V-O_\epsilon(1).
$$
The prime sum is $(\kappa+o(1))n$ by the prime number theorem, where
$$
          \kappa=\sum_{j=1}^{13}\frac{f(j)}{j(j+1)}+\frac{f(14)}{14}
                  >201/100 .
$$
All rows have orders zero or at least 3 above $n$. Hence the
[general cut bound](CUT_BUDGET.md#1-general-form) gives
$\log P\ge G+V/3-2\vartheta(n)-\epsilon V-O_\epsilon(1)$.
Give this last estimate weight $1/1000$ and the previous one
$999/1000$, take $\epsilon=1/10000$ and drop $t\log(F/B)>0$.
The limiting coefficients of $n,V$ exceed $1/200,1/5000$
respectively. For bounded $n$ use $V\ge\log(N!/n!)\to\infty$
to absorb constants. This proves (1).

The [independent check](../experiments/mixed_cut.py) minimizes the
cost over finite ranges including $j=0$ and recomputes all four
coefficients as exact fractions.
