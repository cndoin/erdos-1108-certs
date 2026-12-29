# Simultaneous order-one primes on the two sides of a cut

**Paper proof for review using the [external truncated height inequality](HEIGHT_REPLAY.md).**
The [Lean file](../spectral/SplitPrimes.lean) verifies two prime support
identities. There is no term bound and the sum itself can be arbitrary.

## 1. Statement

Let $F$ be a binary factorial sum of maximum $N\ge2$ and put $H=\log(N!)$.
A cut is a consecutive pair of selected indices $i<j$ in the ordered
list, with $A_i$ the sum through $i!$ and $B_j$ the sum from $j!$
onwards. Put
$$
       g_i=\gcd(F,i!)=\gcd(A_i,i!),\quad
       T_i=\log(i!/g_i),\qquad U_j=\log(N!/j!).
$$
Take any set of primes $S$ containing all primes through $N$ and
all prime divisors of $F$, of total log weight at most $CH$.
The minimal such set has weight $O(H)$ by Chebyshev and $F\le2N!$.
Write $P_S(a)$ for the product of primes outside $S$ of order one in
$a$, and $R_S(a)$ for the radical outside $S$.

For every $\epsilon>0$, outside $O_{\epsilon,C}(1)$ cuts,
$$
 \begin{split}
  \log P_S(A_i)&\ge T_i-\epsilon H,\\
  \log P_S(B_j)&\ge U_j-\epsilon H,\\
  \log P_S(A_i B_j)&\ge \log(N!/g_i)-\epsilon H.                         \tag{1}
 \end{split}
$$
The first two bounds are within $\epsilon H+O(1)$ of the full log
sizes of the normalized sides $A_i/g_i$ and $B_j/j!$. The primes
on the two sides are disjoint because $A_i+B_j=F$. One can enlarge
$S$ after seeing the word, subject to the weight bound and using
the same set at all cuts.

For instance, if $\gcd(F,N!)$ has log size $o(H)$, all but boundedly
many cuts carry at least $(1-2\epsilon)H$ in these primes of the
product for large $N$. A powerful $F$ itself can still have no
order-one primes. The conclusion concerns the two partial sums.

## 2. An estimate for a progression with an excluded set

Let $M$ be a positive integer and take a single class mod $M$,
with common gcd $g$ and $T=\log(M/g)$. Assume $S$ includes the
prime divisors of $M$ and has log weight $\le C_0 T$.
Fix $D>0$ and $0<\delta<1$. Only $O_{\delta,D,C_0}(1)$ integers
in the class satisfy
$$
             M\le A\le M\exp(DT),\qquad
             \log R_S(A)\le (1-\delta)T.                                \tag{2}
$$
For bounded $T$ this follows by spacing. Otherwise use the
[progression argument](POWERFUL_PREFIXES.md#3-counting-in-the-progression)
with the following parameters. Split $\log(A/M)$ into bands
$[uT,(u+\delta/4)T]$, a bounded number. For $k$ values in a band,
using repetitions, $x=A_0/M$ has height at least $(1+u)T$ and
the integral shifts $(A_i-A_0)/M$ have height at most $(u+\delta/4)T$.
The same simple normal crossings divisor gives a log canonical height
at least $(k-1)(1-\delta/4)T+O(1)$. The truncated count is at most
$C_0 T+k(1-\delta)T+O(1)$ since each prime in $S$ is charged only
once. Choose $k$ large enough that the coefficient difference is
positive and the error coefficient small relative to this difference
divided by $k(1+D)$. This is possible because the ample height
is $O(k(1+D)T)$. As in the cited argument the exceptional polynomial
then vanishes on the whole Cartesian power and bounds the number
of values. This proves (2), with no restriction $D\le1$.

## 3. Proof of the prefix inequality

For fixed $0<\epsilon<1$, group occupied endpoints $i$ into bands
of $\log(i!)$ of width at most $\epsilon H/8$. In one band let
$n$ be the first endpoint, $M=n!$, $g=g_n$ and $T=T_n$.
All later $A_i$ in the band have the same residue modulo $M$.
Since $g_n\mid g_i$,
$$
        T_i\le T+\epsilon H/8,\qquad
        \log(A_i/g)\le T+\epsilon H/8+\log2 .
$$
Suppose $\log P_S(A_i)<T_i-\epsilon H$. Then $T>7\epsilon H/8$.
Removing $g$ changes no prime orders outside $S$.
By [the fresh radical inequality](../spectral/FreshSimple.lean),
$$
 2\log R_S(A_i)\le\log(A_i/g)+\log P_S(A_i)
          <2T-3\epsilon H/4+\log2 .
$$
Thus for large $H$ we can apply (2) with $\delta=\epsilon/4$,
$D=1$ and $C_0=2C/\epsilon$ using $T\le H$.
The prefixes are distinct and we obtain a bounded number of failures
per band, hence in total. Small $H$ only costs a bounded number.
This proof uses the exact gcd at the lower end of the band.

## 4. Joining the two sides

For $U_j\le\epsilon H$ the second inequality is automatic. For the
other starts apply the [suffix estimate](SUFFIX_SUPPORT.md#1-the-suffix-theorem)
in dyadic bands from $\epsilon H$ to $H$ with relative loss $\epsilon$,
increasing the weight constant to $2C/\epsilon$. The same assertion
for $B_j$ follows since $j!$ is supported in $S$.
Use the first two inequalities with loss $\epsilon/3$ each.
There are at most $3/\epsilon$ cuts with
$\log(j!/i!)>\epsilon H/3$, since these increments sum to at most $H$.
At the remaining cuts
$$
    T_i+U_j=\log(N!/g_i)-\log(j!/i!).
$$
Every prime outside $S$ divides at most one side. Consequently
$P_S(A_iB_j)=P_S(A_i)P_S(B_j)$, giving (1). These identities are
`fresh_excluded` and `fresh_cut_product`.

## 5. Bounded completions on longer intervals

Here is a consequence that allows arbitrary branching of the high
digits. Fix $0<\alpha<1$, $q\ge2$ integral and $0<c<(q-1)\alpha$.
Prescribe **any** digits below $n$, with sum $a$ satisfying
$$
                 \log(n!/\gcd(a,n!))\ge\alpha\log(n!).
$$
Among all nonempty subsets of $[n,\lfloor(1+c)n\rfloor]$ only
$O_{\alpha,q,c}(1)$ appended sums have order zero or at least $q$
at every prime above $n$. Indeed set $M=n!$ and exclude primes
through $n$. Then $T\ge\alpha\log M$, while
$\log(A/M)\le(c+o(1))\log M$. At the remaining primes,
$$
          q\log R_S(A)\le\log(A/g)\le
             (1+c/\alpha+o(1))T .
$$
This gives (2) with fixed positive slack. Factorial dominance
distinguishes the subsets. When the lower sum is fixed and positive, the
[one-gap argument](CUT_BUDGET.md#3-the-fixed-lower-sum)
even rules out all powerful completions up to $(2-\epsilon)n$
for large $n$. In the full generality of the gcd condition the
bounded count leaves the existence of isolated solutions open.

## 6. Powerful prefixes with few small prime divisors

Fix $0<\alpha<1$. Among the occupied prefixes of an arbitrary word
through $N!$, at most $O_\alpha(\log(2N))$ are powerful and have
at most $i^{1-\alpha}$ distinct prime factors through their endpoint
$i$. The same upper bound holds for prefixes for which all prime
orders are either zero or at least $i^\alpha$.

In fact whenever $g_i$ has at most $i^{1-\beta}$ prime factors for
fixed $0<\beta<1$, we have $T_i\ge(\beta-o(1))\log(i!)$.
For $z=i^{1-\beta}(\log i)^2$ the primes through $z$ contribute
at most $i\sum_{p\le z}\log p/(p-1)=i(\log z+O(1))$ to $\log g_i$
by the prime Mertens bound. The larger primes contribute
$O(i^{1-\beta} i\log i/z)=o(i\log i)$ by Legendre. Now truncate the
word at each dyadic upper endpoint, using its actual last occupied
index as $N$ in (1). For $i$ above half the dyadic upper
endpoint, $\log(i!)\ge H/3$ for large $i$.
Taking $\epsilon=\beta/10$ gives a positive log weight of simple
primes except at boundedly many cuts, plus at most one terminal
prefix without a cut. This proves the first bound with $\beta=\alpha$.
For the second, the total number of prime divisors is at most
$\log(2i!)/(i^\alpha\log 2)\le i^{1-\alpha/2}$ eventually, so use
$\beta=\alpha/2$.

[Exact tests](../experiments/split_primes.py) cover all 9,217 cuts
through maximum 11, including 1,482 cuts with nonempty simple parts
outside $S$ on both sides. The estimates using heights remain on paper.
