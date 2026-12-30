# How many factorial prefixes survive every finite congruence test?

**Research proof for review.** This note uses the estimates proved in
[the simple-prime sieve](SIMPLE_PRIME_SIEVE.md). The distinction
between a local extension and a single integer solution is essential.

For a binary word of length $N$, put $F_N=\sum_{j=1}^N\epsilon_j j!$.
A continuation adds a finite sum of distinct factorials with indices
strictly greater than $N$. The empty continuation is permitted.
Call a word locally admissible for powerful numbers if
$$
\forall M\ge1\quad\exists\text{ a continuation }T,\quad
\exists\text{ a positive powerful integer }B:
\quad F_N+\sum_{j\in T}j!\equiv B\pmod M. \tag{1}
$$
Both $T$ and $B$ may depend on $M$. A finite list of moduli is covered
by using its lcm. This definition does not impose a bound on the last
index or on $B$.

**Theorem.** For some absolute constants $0<C_0\le C_1<\infty$:

* The number of words with $\gcd(F_N,(N+1)!)=1$ is
  $(C_0+o(1))\,2^N/\log N$. Every such word even satisfies (1) with
  $B$ a perfect power of an exponent at least two allowed to depend on $M$.
* The number of words satisfying (1) is
  $(C_1+o(1))\,2^N/\log N$.
* The same second asymptotic holds if one asks only for
  $p\not\parallel F_N$ for all $2p\le N+1$.

In particular the logarithmic upper bound for the local obstruction
is sharp in order of magnitude. This is **not** a lower bound on
the number of genuine powerful sums, or on the number of words
extendible to a genuine powerful sum. It does not settle the fixed-$k$
perfect power question.

## 1. A deterministic extension

For $p\le N+1$ the residue modulo $p$ is fixed. Use the sufficient condition
$$
p\not\parallel F_N \quad (2p\le N+1),\qquad
p\nmid F_N \quad ((N+1)/2<p\le N+1). \tag{2}
$$
For each new index $j>N$, if $j+1$
is prime, choose the bit to avoid residue zero modulo $j+1$. The two
choices are distinct since $j!$ is a unit there. All later changes
vanish at that prime. The other new bits are free. To handle any $M$,
perform this process at least through its largest prime divisor and
append one further factorial at a sufficiently large index if needed
for positivity (take an index beyond $M+2N+2$). Under (2) all initially
repeated prime divisors up to $N+1$ are
preserved to order at least two. Every new prime divisor of $M$
above $N+1$ has been avoided. For $M=1$ the congruence is automatic.

Let $V$ be the resulting positive sum. Write $V=ab$ with $a$ the
product of all full prime powers in $V$ supported on primes dividing
$M$. Thus $a$ is powerful and $\gcd(b,M)=1$. Euler's theorem gives
$B=ab^{1+\varphi(M)}\equiv V\bmod M$, and $B$ is powerful. If the
original prefix is coprime to $(N+1)!$, we have $a=1$ and obtain
a perfect power.

Conversely a prime $p\parallel F_N$ with $2p\le N+1$ rules out (1)
using $M=p^2$. It remains to count these conditions. In particular we
must justify that requiring all the small primes to be avoided does not
eliminate the main term.

## 2. Avoidance probabilities

Use one infinite sequence of independent fair bits. For every prime $p$
use the sum through $p-1$ to test divisibility, and the sum through
$2p-1$ to test simple divisibility. These residues then remain fixed.
Let $H_0(x)$ be the probability of no divisibility for $p<x$ and
$H_1(x)$ that of no simple divisibility for $p<x$.
We will show
$$
H_i(x)\sim C_i/\log x\qquad (i=0,1). \tag{3}
$$

As in the companion note, a block $[X,2X)$ has interior primes
$p\ge X+\lceil X^{9/10}\rceil$ and the remaining boundary primes.
Write $M(U,V)=\prod_{U\le p<V}(1-1/p)$. Sections 4 and 5 there give,
uniformly in any assignment of bits below $U$, for integers $U$ large
and $V=2^jU$,
$$
\Pr(\text{no interior divisibility in the successive blocks})
=M(U,V)(1+O(1/\log U)). \tag{4}
$$
The proof uses only successive doubling of the initial scale, so $U$
need not be a power of two. All tests use finitely many bits.

### A starting point with low boundary cost

For large integer $Y$ consider each integer $t\in[Y,2Y)$ and fix the
bits below $t$ to give just $1!$. All primes below $t$ are avoided.
Let $b(t)$ be the conditional probability of any divisibility at the
first boundary $[t,t+\lceil t^{9/10}\rceil)$. We claim
$$
Y^{-1}\sum_{Y\le t<2Y} b(t)\ll 1/\log Y. \tag{5}
$$
The case $p=t$ contributes zero. Split $p-t$ into dyadic ranges
$L\le p-t<2L$, up to $L\ll Y^{9/10}$. For each such $p$ there are
at most $2L$ choices of $t$. By (4) of the companion note the hit
probability is $\ll 1/Y+R_p(2L)/L^{5/2}$, using the bits $[t,p)$.
The sum of the $1/Y$ parts after averaging is $O(Y^{-1/10})$.
For $L\le Y^{12/25}$ the diagonal and off-diagonal bounds from
(5) of that note give per range
$$
\ll\frac{1}{\sqrt L\log Y}+\frac{L^{3/2}}{Y}.
$$
For larger $L$ use its (6) with $K=\lfloor Y^{12/25}\rfloor$ for
$\ll \sqrt L(1/(K\log Y)+K/Y)$. These estimates remain valid for
$Y\le p<3Y$ by splitting the prime range at $2Y$.
Their dyadic sum proves (5).

Choose $t$ with $b(t)\ll 1/\log Y$. Conditional on this fixed prefix,
interior avoidance up to $V=2^jt$, $j\ge1$, has probability (4).
A first boundary hit together with that avoidance costs at most
$O(b(t)M(2t,V))$, by conditioning below $2t$ and keeping only later
interior tests. For a later block $X\ge2t$, the probability of any
boundary hit given only the fixed initial prefix is $O(X^{-1/10})$:
use (3) of the companion note on $[t,p)$, which has length at least
$X/2$. The cost together with later interior avoidance is then
$O(X^{-1/10}M(2X,V))$. Dividing all costs by $M(t,V)$ and summing gives
$$
O\left(b(t)+\sum_{X=2t,4t,\ldots <V}
    X^{-1/10}\frac{\log(2X)}{\log t}\right)
=O(1/\log Y).
$$
Fix $Y$ sufficiently large. The initial prefix has fixed positive
probability $2^{1-t}$. We conclude that $H_1(V)\ge H_0(V)\gg1/\log V$,
and by monotonicity the same holds for every sufficiently large real
argument.

### Convergence of the normalized counts

For large dyadic $X$, (9) of the companion note applies to the past
event for $H_0(X)$ since it is determined below $X$. Reinstating the
boundary costs $O(X^{-1/10})$ unconditionally. For $H_1(X)$ replace
the test on $[X/2,X)$ by avoidance of divisibility. This makes the
past event measurable below $X$ and changes its probability, or that
of any intersection with it, by at most $O(1/X)$ via the double-hit
bound. Likewise, replacing simple tests by ordinary ones on $[X,2X)$
costs $O(1/X)$. Hence for both $i$,
$$
H_i(2X)=H_i(X)M(X,2X)(1+O(1/\log^2 X))+O(X^{-1/10}).
$$
The lower bound just proved makes the additive error absorbable into
the relative error. The product of relative correction factors along
dyadic scales converges to a finite positive number by absolute
summability. Mertens' product estimate, or partial summation as in
Section 3 of the companion note, gives (3) along powers of two.
Monotonicity and $\log(2X)/\log X\to1$ give (3) everywhere.

## 3. Closing the local count

The coprimality probability is exactly $H_0(N+2)$. The necessary
condition from Section 1 has probability $H_1(\lfloor(N+1)/2\rfloor+1)$.
To get (2), it suffices to demand ordinary avoidance on the upper half
as well. Its probability differs from $H_1(N+2)$ by $O(1/N)$: in the
infinite bit model the only discrepancy is a repeated divisor in that
half, which has probability $\ll\sum_{p>N/2}1/p^2$. The combined event
is determined by the first $N$ bits. Formula (3) now gives matching
upper and lower asymptotics for (1).

**Formal check.** [AuditLocalPower.lean](../lean/AuditLocalPower.lean)
proves the coprime-prefix construction for every nonempty positive-index
prefix, with all new indices strictly between $N$ and $M$ and exponent
$1+\varphi(M)$. The exponent can vary with $M$. This formalization does
not concern the asymptotic counts or the more general nonunit case.

**Implication for the global problem.** Any proof that every sufficiently
long prefix fails some congruence irrespective of continuation would
contradict the construction. A complete argument can still use the
actual largest index, the size of the target, more restrictions on
the continuation, or a fixed exponent. The local count itself gives no
infinite sequence of positive powerful integer sums.

The [finite controls](../experiments/local_admissibility_controls.py)
exercise the sufficient condition and the residue construction.
