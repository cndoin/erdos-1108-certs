# A sieve above the factorial indices

**Status.** Analytic proof proposed for independent review. No height
conjecture is used. The calculations and Lean lemmas elsewhere in the
repository do not certify this argument. No claim of priority is made.

## 1. Result

Let $S$ be a uniform $r$-subset of $\{1,\ldots,N\}$ and
$F=\sum_{j\in S}j!$. Write $p\parallel x$ if $p\mid x$ but $p^2\nmid x$.
All logarithms are natural. For $N$ tending to infinity set

$$
v=\tfrac1{10}\sqrt{\log N},\qquad z=\exp(\exp v).
$$

**Theorem.** Uniformly in $N^{3/4}\le r\le N-N^{3/4}$ and in the
integer shift $b$,
$$
\Pr(\text{no prime }N<p\le z\text{ satisfies }p\parallel F+b)
=(1+o(1))\,(\log N)e^{-v}. \tag{1}
$$
The same holds for independent Bernoulli bits of parameter
$\alpha\in[N^{-1/4},1-N^{-1/4}]$ in place of a fixed cardinality.
The estimates are asymptotic. In particular $z>N$ is required and
the displayed parameters give no useful numerical cutoff at moderate $N$.

**Corollary.** Uniformly in **all** $1\le r\le N$,
$$
\frac{\#\{S\subseteq[1,N]: |S|=r,\ F(S)\text{ powerful}\}}{\binom Nr}
\le (1+o(1))\,(\log N)e^{-\sqrt{\log N}/10}. \tag{2}
$$
Summing against the binomial weights gives the same upper bound as a
fraction of all words. For the central range this follows immediately
from (1) with $b=0$. Outside that range use just the two elementary
endpoint estimates in [Section 1 of the cardinality argument](UNIFORM_CARDINALITY.md),
$O(r/N)$ and $O(1-r/N)$ for the original sum. They use the prime
number theorem in short intervals and a fixed congruence, independently
of the small-prime probability calculation. In particular $N^{-1/4}$
is negligible here.

The upper bound decays faster than every fixed negative power of
$\log N$. It concerns **actual sums through index $N$**. It does not
apply to prefixes with arbitrary higher terms appended. In fact, the
[local count](LOCAL_ADMISSIBILITY.md) illustrates the difference.
Neither a positive lower bound for the number of powerful sums nor
finiteness follows from (1).

## 2. Averaged distribution in residue classes

Let $K=2\lceil5v\rceil$, $D=z^K$ and let $\mathcal M$ contain all
integers $2\le m\le D$ with **all** prime factors greater than $N$
and with $\Omega(m)\le K$, counting multiplicity. Square factors are
allowed. We prove, for either law in the theorem,

$$
\sum_{m\in\mathcal M}\max_{u\bmod m}
  \left|\Pr(F\equiv u\bmod m)-\frac1m\right|\ll N^{-1/4}. \tag{3}
$$

The proof uses the small size of a difference of two short factorial
words **after division by their common factorial**. The main step is
to amplify an entire set of exceptional primitive frequencies, so
that a bound for the average collision count pays for their total mass.

Take $\alpha=r/N$ for the fixed-cardinality model, and let
$\theta=\min(\alpha,1-\alpha)$. Put $e(t)=\exp(2\pi i t)$ and use
$\|t\|$ for distance to the nearest integer. For $d\in\mathcal M$ and
$a$ a unit modulo $d$, put
$$
E_d(a)=\min_{\beta\in\mathbb R/\mathbb Z}
     \sum_{j=1}^N \|a j!/d+\beta\|^2.
$$
Define $T=4\log D/\theta$, $B_d=\{a\in(\mathbb Z/d\mathbb Z)^\times:
E_d(a)\le T\}$. For $a\notin B_d$ among the units,
$$
|\mathbb E e(aF/d)|\le (N+1) D^{-16}. \tag{4}
$$
Indeed
$|1-\alpha+\alpha e(t)|\le\exp(-4\theta\|t\|^2)$ by the sine bound.
For independent bits use $\beta=0$. For fixed size integrate
$$
e(-r\beta)\prod_{j=1}^N(1-\alpha+\alpha e(a j!/d+\beta))
$$
over $[0,1]$ and divide by the binomial mass at $r$. This mass is at
least $1/(N+1)$ since $r$ is a mode. The lower bound on the energy
holds uniformly in $\beta$.

### 2.1 A short interval detects many frequencies at once

Let $L=2\lceil4\log D\rceil$, and use the first $\lfloor N/L\rfloor$
disjoint consecutive intervals $I$ of length $L$ in $[1,N]$. Ignore
the final incomplete interval. For each $a\in B_d$ fix a minimizing
$\beta_a$. Assign $a$ to $I$ when
$$
\sum_{j\in I}\|a j!/d+\beta_a\|^2\le 4LT/N.
$$
For large $N$, at least half the intervals receive $a$: at most
$N/(4L)$ intervals can fail. Write $B_{d,I}$ for the assigned set.

For this interval alone let $U_I$ be the sum of the factorials at a
uniformly chosen set of exactly $L/2$ positions of $I$. Write
$\phi_{d,I}(a)=\mathbb E e(aU_I/d)$ and
$$
C_{d,I}=\sum_{a\bmod d}|\phi_{d,I}(a)|^2
       =d\Pr(U_I\equiv U'_I\bmod d),
$$
where the copy $U'_I$ is independent. These auxiliary sampling laws
are used only to count frequencies.

Let
$$
k=\left\lfloor\frac{\sqrt N}{200L\sqrt T}\right\rfloor .
$$
This tends to infinity since $\log D=N^{o(1)}$ and
$T\le 4N^{1/4}\log D$. Set $A=\{0\}\cup B_{d,I}$ and take $\beta_0=0$.
For any $a_1,\dots,a_k$ in $A$, including repetitions, and every
$J\subset I$ of size $L/2$, the distance to an integer of
$$
\frac{a_1+\cdots+a_k}{d}\sum_{j\in J}j!
       +\frac L2\sum_{i=1}^k\beta_{a_i}
$$
is at most $k\sqrt L\sqrt{4LT/N}\le1/100$ by Cauchy–Schwarz.
The second summand is independent of $J$. Thus on the whole sumset
$kA$ one has $|\phi_{d,I}|^2\ge\cos^2(2\pi/100)>9/10$.

The sumset cannot be the entire group. The largest atom of $U_I$
modulo $d$ is at most $3/4$: the first two positions $j,j+1$ have
distinct weights since $j\cdot j!$ is a unit modulo $d$. Exactly one
of the positions is chosen with probability $L/(2(L-1))\ge1/2$.
On this event interchanging the two choices pairs equal-probability
outcomes with different residues. Therefore $C_{d,I}\le 3d/4$.

We give the elementary sumset argument also for composite $d$. If $A$
contains zero and all its other elements are units, then for nonempty $X$
$$
|X+A|\ge\min(d,|X|+|A|-1).
$$
Induct on $|A|$. For $A=\{0\}$ or $X$ the full group this is immediate.
Otherwise some $x\in X$ has $x+A\not\subseteq X$: invariance under
translation by even one unit would fill the group. Replace $X$ by
$X'=X\cup(x+A)$ and $A$ by $A'=\{a\in A:x+a\in X\}$.
The new sizes have the same sum, $0\in A'$, $|A'|<|A|$, and
$X'+A'\subseteq X+A$, proving the claim. Iteration and the strict
non-saturation above imply
$$
1+k|B_{d,I}|\le |kA|\le (10/9)C_{d,I}. \tag{5}
$$

### 2.2 Averaging collisions over the moduli

Put $H=\binom L{L/2}$. If $I$ starts at $s$, divide both factorial
sums by $s!$, a unit modulo every $d\in\mathcal M$. Distinct choices
give a **nonzero** integer difference after division: each factorial
strictly exceeds the sum of all smaller positive-index factorials.
The difference has absolute value at most $2N^{L-1}$ since successive
factorials grow by at least a factor 2. Thus it has at most $L$ distinct
prime factors above $N$ for large $N$. It has at most $(L+1)^K$ divisors
in $\mathcal M$: encode at most $K$ factors with repetitions in sorted
order, padding with ones. Equal choices occur with probability $1/H$
and give at most $D$ divisors. Summing the exact collision formula,
$$
\sum_{d\in\mathcal M} C_{d,I}/d \le D/H+(L+1)^K. \tag{6}
$$
Here $H\ge 2^L/(L+1)$ so $D/H=o(1)$. Averaging (5) over $I$,
using the half-interval coverage for each frequency, gives
$$
\sum_{d\in\mathcal M}|B_d|/d
\ll k^{-1}\big(D/H+(L+1)^K\big).
$$
The exponents are important:
$$
K=10v+O(1),\quad \log(L+1)=v+O(\log v),\quad
(L+1)^K=N^{1/10+o(1)},\quad k^{-1}\le N^{-3/8+o(1)}.
$$

### 2.3 Frequencies with a common divisor

In Fourier inversion modulo $m$ reduce each nonzero frequency $j/m$
to $a/d$ in lowest terms. Then $d\mid m$ and $d\in\mathcal M$.
All terms outside the sets $B_d$ together contribute at most
$D(N+1)D^{-16}$ to the left side of (3), using the factor $1/m$ in
each inversion. Each exceptional $a/d$ contributes at most
$$
\sum_{\substack{m\in\mathcal M\\ d\mid m}}1/m
\le (1+\log D)/d.
$$
Since $1+\log D=N^{o(1)}$, the total is at most
$N^{-11/40+o(1)}$, establishing (3).

## 3. Simple prime factors above the last index

Put $\mu=\sum_{N<p\le z}1/p=v-\log\log N+o(1)$ by Mertens' estimate.
Apply the two Bonferroni bounds through orders $K-1,K$ to the events
$p\mid F+b$. Each nonempty intersection used corresponds to a distinct
squarefree $m\in\mathcal M$. By (3) the total replacement error at
either order is $O(N^{-1/4})$ when replacing each intersection probability
by $1/m$. For independent events of probabilities $1/p$ the same two
bounds bracket $\prod_{N<p\le z}(1-1/p)$ and differ by at most
$$
\mu^K/K!\le(e\mu/K)^K\le e^{-10v}
$$
for all sufficiently large $N$. The product is asymptotic to
$(\log N)/\log z=(\log N)e^{-v}$. Finally every $p^2$ in this prime
range also belongs to $\mathcal M$, and (3) gives
$$
\sum_{N<p\le z}\Pr(p^2\mid F+b)\le
  \sum_{p>N}1/p^2+O(N^{-1/4})=O(N^{-1/4}).
$$
Hence replacing avoidance of all hits by avoidance of simple hits
does not change the asymptotic. This proves (1).

## Scope and inputs

The primary estimates used here are elementary Fourier inversion on
finite cyclic groups, the sumset argument proved above, and Mertens'
prime estimates (see [the earlier derivation](SIMPLE_PRIME_SIEVE.md)).
The short-interval prime theorem is used only to pass from (1) to
the sparse endpoint in (2). The finite [controls](../experiments/above_index_controls.py)
test parts of the proof on small instances; they are not evidence for
the numerical onset of an asymptotic statement.
