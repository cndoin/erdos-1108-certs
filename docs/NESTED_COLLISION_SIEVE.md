# A power saving for powerful sums of factorials

**Status.** Proposed analytic proof for independent review. This note
strengthens the [above-index sieve](ABOVE_INDEX_SIEVE.md) by replacing
the single collision estimate with a nested family of shorter intervals.
No numerical onset, complete Lean proof or priority claim is asserted.

## 1. Statement

Let $N$ be an integer tending to infinity, $\eta=1/100$,
$z=\exp(N^\eta)$ and $F=\sum_{j=1}^N\epsilon_j j!$. All logarithms are
natural. Under either of the following laws,

* the support is a uniform $r$-subset with $N^{3/4}\le r\le N-N^{3/4}$,
* the bits are independent of common mean
  $N^{-1/4}\le\alpha\le1-N^{-1/4}$,

the following holds uniformly in the indicated parameters and in
**every** integer $b$:
$$
\Pr(\text{no prime }N<p\le z\text{ divides }F+b\text{ exactly once})
=(1+o(1))\frac{\log N}{N^{1/100}}. \tag{1}
$$
Thus the number of powerful sums among the words of any given
cardinality $1\le r\le N$ is at most
$$
(1+o(1))\binom Nr\frac{\log N}{N^{1/100}}. \tag{2}
$$
For the two endpoint ranges of (2), use only the elementary
$O(r/N)$ and $O(1-r/N)$ estimates for actual sums in
[Section 1 of the uniform cardinality note](UNIFORM_CARDINALITY.md).
These endpoint estimates use a theorem on primes in short intervals.
The proof of (1) itself needs only elementary estimates, including
Mertens' theorem. In particular the same upper bound on the proportion
of powerful values holds for all $2^N$ words by taking $\alpha=1/2$.
The count in (2) can grow without bound. This is not a solution to the
global finiteness questions.

## 2. Frequency reduction

Set
$$
K=2\lceil 1.9\eta\log N\rceil,\quad
D=z^K,\quad \mathcal M=\{2\le m\le D:
  p\mid m\Rightarrow N<p\le z,\ \Omega(m)\le K\}.
$$
Here $p$ always denotes a prime, $\Omega$ counts factors with multiplicity
and the last restriction on $\Omega$ is imposed on all $m$.
We show the aggregate discrepancy estimate
$$
\sum_{m\in\mathcal M}\max_{u\bmod m}
\left|\Pr(F\equiv u\bmod m)-1/m\right|\ll N^{-1/50}. \tag{3}
$$

Take $\alpha=r/N$ in the fixed-size case and
$\theta=\min(\alpha,1-\alpha)$. Put $T=4\log D/\theta$.
For $d\in\mathcal M$ let $B_d$ be the set of units $a\bmod d$ such that
$$
\min_{\beta\in\mathbb R/\mathbb Z}
\sum_{j=1}^N\|a j!/d+\beta\|^2\le T ,
$$
where $\|x\|$ denotes distance to an integer.
For a unit outside $B_d$ the Fourier coefficient
$|\mathbb E\exp(2\pi i aF/d)|$ is bounded by $(N+1)D^{-16}$.
Indeed each independent bit contributes at most
$\exp(-4\theta\|t\|^2)$ at phase $t$. In the fixed-size case insert
the common phase $\beta$, integrate after multiplying by
$\exp(-2\pi i r\beta)$ and divide by the binomial mass at its mode $r$,
which is at least $1/(N+1)$.

Inverting modulo each $m$ and reducing every nonzero frequency to its
lowest denominator $d\mid m$, the left side of (3) is at most
$$
D(N+1)D^{-16} + (1+\log D)\sum_{d\in\mathcal M}|B_d|/d. \tag{4}
$$
This uses $\sum_{m\le D:d\mid m}1/m\le (1+\log D)/d$.

## 3. Auxiliary random sums on nested intervals

Group primes in $(N,z]$ into classes indexed by
$0\le i\le J=\lfloor\log_2(N^\eta/\log N)\rfloor$ according to
$$
2^i\log N\le\log p<2^{i+1}\log N .
$$
A profile $\mathbf n=(n_0,\ldots,n_J)$ records how many prime factors
of $d$ are in each class, with repetition. Thus $\sum n_i\le K$.
Define
$$
W_i=\sum_{j=0}^i 2^j n_j,\qquad
L_i=36W_i,\qquad L=36K 2^J,\qquad R=\lfloor N^{1/16}\rfloor.
$$
All $L_i$ are integers with $L_i\le L=N^{\eta+o(1)}$.

Fix an interval of $2L$ consecutive indices contained in
$[\lceil N/2\rceil,N]$, starting at $s$. For $0\le h<L$ write
$$
w_h=(s+2h+1)!-(s+2h)!=(s+2h)(s+2h)! .
$$
All weights are units modulo each $d\in\mathcal M$. For independent
uniform digits $X_h\in\{0,\ldots,R-1\}$ set $U_l=\sum_{0\le h<l}X_h w_h$
for $0\le l\le L$, and let $U'_l$ use an independent copy. These digits
are only a device for counting frequencies, not the bits defining $F$.

Write $P_l(m)=\Pr(U_l\equiv U'_l\bmod m)$, including $P_l(1)=1$.
For each $m$, this is nonincreasing in $l$: it is the mean of squared
Fourier coefficients of $U_l$ on the cyclic group, each of which is
multiplied by a number of absolute value at most 1 when a digit is added.
Moreover distinct strings give distinct integer sums. Indeed
$w_{h+1}/w_h>(N/2)^2>R$ for sufficiently large $N$, so the highest
differing digit dominates the earlier ones by a geometric series.
Consequently $\Pr(U_l=U'_l)=R^{-l}$.

### A recursive collision inequality

Let $\mathcal D_i$ consist of integers with exactly the specified prime
counts through class $i$ and no other prime factors. Use only primes in
$(N,z]$. Put $\mathcal D_{-1}=\{1\}$, $L_{-1}=0$ and
$S_i=\sum_{d\in\mathcal D_i}P_{L_i}(d)$, so $S_{-1}=1$.
If $n_i=0$ then $S_i=S_{i-1}$. Otherwise put
$$
M_i=\left\lfloor73W_i/2^i\right\rfloor,\qquad
A_i=\binom{M_i+n_i-1}{n_i}.
$$
We have
$$
S_i\le 1+A_i S_{i-1}. \tag{5}
$$

To prove this, every $d\in\mathcal D_i$ is at most $N^{2W_i}$.
The event of identical digit strings contributes at most
$N^{2W_i}R^{-36W_i}\le 1$ for large $N$, since
$36\log R/\log N\to36/16>2$.

For distinct strings, divide the difference by $s!$, a unit at all
the primes under consideration. The nonzero integer
$\Delta=(U_{L_i}-U'_{L_i})/s!$ satisfies
$$
|\Delta|\le R\sum_{h<L_i}w_h/s!
 \le R N^{2L_i}\le N^{73W_i}.
$$
The middle bound follows by telescoping all consecutive factorial
differences, including the omitted differences between pairs.
There are at most $M_i$ distinct primes of class $i$ dividing $\Delta$.
For each $d_0\in\mathcal D_{i-1}$ dividing $\Delta$, there are at most
$A_i$ ways to choose the remaining $n_i$ factors, allowing repetition
even when their full power does not divide. Taking expectations bounds
the off-diagonal term by
$A_i\sum_{d_0\in\mathcal D_{i-1}}P_{L_i}(d_0)\le A_iS_{i-1}$.
The last inequality uses monotonicity, not a conditional independence
assumption on the prime divisors of a difference. This proves (5).

### Total cost of all profiles

For a nonempty profile with $k_0=\sum n_i$, (5) gives
$S_J\le (K+1)\prod_{i:n_i>0} A_i$. The geometric series gives
$$
\sum_{i:n_i>0} M_i\le73\sum_{j=0}^J n_j\sum_{i=j}^J 2^{j-i}
 \le146 k_0.
$$
By counting subsets in disjoint boxes,
$\prod A_i\le\binom{147k_0}{k_0}\le(147e)^{k_0}< e^{6K}$.
There are $\binom{K+J+1}{J+1}\le2^{K+J+1}$ profiles including the empty one.
Since $P_L(d)\le P_{L_J}(d)$ for each profile,
$$
\sum_{d\in\mathcal M}P_L(d)
\le (K+1)2^{K+J+1}e^{6K}
\le N^{0.265+o(1)}. \tag{6}
$$
Indeed $K=(0.038+o(1))\log N$ and
$J\log2\le0.01\log N$, so the exponent is bounded by
$0.038(6+\log2)+0.01<0.265$.

## 4. From collisions to the exceptional mass

Partition $[\lceil N/2\rceil,N]$ into complete intervals of $2L$ terms
and ignore the last incomplete interval. Each $a\in B_d$ with a fixed
minimizing phase $\beta_a$ has energy at most $16LT/N$ on at least
half these intervals: at most $N/(16L)$ can exceed that threshold.
Let $B_{d,I}$ consist of the frequencies satisfying this local threshold
on $I$.

For the weights in $I$, the phase $\beta_a$ cancels on taking pairwise
differences. Thus
$\sum_{h<L}\|a w_h/d\|^2\le 32LT/N$.
Put
$$
k=\left\lfloor\sqrt N/(1000RL\sqrt T)\right\rfloor,\qquad
A=\{0\}\cup B_{d,I}.
$$
For every frequency $a$ that is a sum of $k$ elements of $A$,
Cauchy–Schwarz and the triangle inequality give, for **every** digit string,
$$
\|aU_L/d\|\le kR\sqrt L\sqrt{32LT/N}\le 1/100.
$$
The squared Fourier coefficient of $U_L$ on this whole sumset exceeds
$9/10$. Its total Fourier mass is $dP_L(d)\le d/R$ by conditioning on
all but the first digit, since $R<d$ and $w_0$ is a unit. Hence the
sumset is proper. The elementary unit sumset inequality proved in
[Section 2.1 of the above-index sieve](ABOVE_INDEX_SIEVE.md) now gives
$$
1+k|B_{d,I}|\le |kA|\le(10/9)dP_L(d).
$$
Average over the intervals, using (6) on each one. Since
$T\le N^{0.26+o(1)}$, we have $1/k\le N^{-0.2975+o(1)}$, and
$$
\sum_{d\in\mathcal M}|B_d|/d\ll N^{0.265+o(1)}/k.
$$
The factor $1+\log D$ in (4) is $N^{0.01+o(1)}$.
The exponent $0.265-0.2975+0.01=-0.0225<-0.02$ proves (3).

## 5. Sieve and conclusion

For $\mu=\sum_{N<p\le z}1/p=\eta\log N-\log\log N+o(1)$ apply the
Bonferroni bounds of orders $K-1,K$ to the events $p\mid F+b$.
Each nonempty intersection corresponds to a distinct modulus in
$\mathcal M$ and one residue class modulo it. By (3) the error in
replacing each truncated sum by its independent model is $O(N^{-1/50})$.
The two independent bounds bracket the product $\prod_{N<p\le z}(1-1/p)$
and differ by at most
$$
\frac{\mu^K}{K!}\le(e\mu/K)^K\le N^{-0.012}
$$
for sufficiently large $N$, since $0.038(\log 3.8-1)>0.012$.
The product is $(1+o(1))(\log N)N^{-\eta}$. All $p^2$ in the range
are also in $\mathcal M$, so (3) bounds the cost of double hits by
$\sum_{p>N}1/p^2+O(N^{-1/50})=O(N^{-1/50})$. Both errors are negligible
relative to the product, proving (1).

The [finite controls](../experiments/nested_collision_controls.py)
check the auxiliary inequalities and exponent arithmetic. These
checks do not replace the asymptotic argument.

## 6. Formal coverage

[AuditNestedCollision.lean](../lean/AuditNestedCollision.lean) checks five
finite steps. The convolution lemma takes the two input mass functions
on a finite additive group and bounds their collision sum after convolution.
The other lemmas verify the diagonal inequality, summation of a pointwise
hit bound, its iteration over nonempty classes and the discounted profile
cost. In particular the pointwise divisor estimate is an explicit
hypothesis of the summation lemma and is proved on paper in Section 3.
The analytic comparison of exponents and the transition to a sieve
asymptotic are not covered by these declarations.
