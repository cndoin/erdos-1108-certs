# Counting survivors of all simple-prime tests up to exp(N^(1/100))

**Status.** Proposed analytic argument for independent review. This
combines the small-prime and above-index estimates in this branch. It
does not use a height conjecture or assume that a local survivor is
powerful.

## Results

Write $F=\sum_{j=1}^N\epsilon_j j!$, $\eta=1/100$, $z=\exp(N^\eta)$
and
$$
G_N=\{p\not\parallel F\text{ for all primes }p\le z\}.
$$
Here $p\parallel0$ is false. Use either independent bits of parameter
$\alpha$ or a uniform $r$-subset with $\alpha=r/N$. For every fixed
$0<\epsilon<1/2$ and $\epsilon\le\alpha\le1-\epsilon$,
$$
\Pr(G_N)=\frac{C(\alpha)+o_\epsilon(1)}{N^\eta}, \tag{1}
$$
uniformly under either law, for the **same** strictly positive continuous
function $C$ on $(0,1)$. In particular, among all binary words, exactly
$(C(1/2)+o(1))2^N/N^\eta$ survive this sieve.

For uniform $r$-subsets and **all** $1\le r\le N$ one has
$$
\Pr(G_N)\ll N^{-\eta}. \tag{2}
$$
Thus (2) also bounds the proportion yielding powerful sums. The order
of magnitude in (2) cannot be improved uniformly by these simple-prime
tests alone. A positive fraction of order $N^{-\eta}$ passing the
tests does **not** say that a positive fraction of that order yield
powerful sums. Larger simple prime divisors may still exist.

## 1. The small-prime constant

For the infinite independent bit model, let $H_\alpha(x)$ be the
probability of no simple divisibility at $p<x$, testing each $p$ on
the bits through $2p-1$. These bits suffice because $p^2\mid (2p)!$.
Then
$$
C(\alpha)=\lim_{x\to\infty}(\log x) H_\alpha(x). \tag{3}
$$
We give details for uniformity in $\alpha$ on $[\epsilon,1-\epsilon]$.
Use [the small-prime sieve](SIMPLE_PRIME_SIEVE.md) and
[the local count](LOCAL_ADMISSIBILITY.md). In their proofs the only
change for biased independent bits is the absolute Fourier factor
bound $\exp(-4\epsilon\|t\|^2)$ in place of $\exp(-2\|t\|^2)$.
The long-window estimate retains exponential decay, and the short-window
bound is still $1/q+O_\epsilon(R/L^{5/2})$ by the same level-set integral
with weight $4\epsilon e^{-4\epsilon t}$. The long and short arguments
only require these bounds, including when earlier bits are prescribed.

Consequently the interior no-divisibility probability in a block
$[X,2X)$ remains $\prod_{X\le p<2X}(1-1/p)(1+O_\epsilon(\log^{-2}X))$
uniformly in earlier bits. The unconditional double-hit and boundary
costs remain $O_\epsilon(1/X)$ and $O_\epsilon(X^{-1/10})$ per block.
The good starting point proof in Section 2 of the local count still
holds: its mean boundary cost is $O_\epsilon(1/\log Y)$ and the
specified initial word has probability at least $\epsilon^{2Y}$
for the fixed sufficiently large $Y=Y(\epsilon)$. One may choose the
starting index separately for each $\alpha$. Thus
$H_\alpha(x)\gg_\epsilon1/\log x$ uniformly.

Replacing the past tests on $[X/2,X)$ by ordinary divisibility
avoidance as in the local count now gives
$$
\frac{H_\alpha(2X)}{H_\alpha(X)}
=\prod_{X\le p<2X}(1-1/p)\left(1+O_\epsilon(\log^{-2}X)\right).
$$
The additive errors above were absorbed using the uniform lower bound.
The correction factors form a uniformly convergent positive product
along dyadic scales. Each $H_\alpha(x)$ is a finite polynomial in
$\alpha$. By Mertens' theorem and monotonicity between dyadic scales,
(3) exists, is uniformly approached on each such compact interval
and is continuous and strictly positive there.

## 2. A version with a short free suffix

Set $m=\lceil N^{0.96}\rceil$. Under either law in (1), freeze any bits
through $N-m$. In the uniform subset model assume that among the $m$
remaining bits the required fraction of ones lies in
$[\epsilon/2,1-\epsilon/2]$. Then, uniformly in this assignment,
$$
\Pr(p\not\parallel F\text{ for all }N<p\le z\mid\text{assignment})
=(1+o_\epsilon(1))(\log N)N^{-\eta}. \tag{4}
$$

Indeed apply [the nested collision proof](NESTED_COLLISION_SIEVE.md)
with the following changes. Keep the ambient $N$, the prime range,
$D,K,R,L$, all profile classes and the divisor estimates unchanged.
Use just the $m$ free positions in the Fourier energy, with the new
sampling proportion in the fixed-size model. The fixed bits give only
a phase. Use complete intervals of length $2L$ in the suffix. In the
local energy threshold and amplification parameter replace the
**number of free positions** $N$ by $m$, giving threshold $16LT/m$
and multiplier $\lfloor\sqrt m/(1000RL\sqrt T)\rfloor$. The positions
still lie above $N/2$ and at most $N$, so factorial ratio bounds do
not change. Here $T\le N^{0.01+o(1)}$ by the lower bound on both
sampling proportions. Thus the inverse multiplier is at most
$N^{-0.4025+o(1)}$, since
$0.48-1/16-0.01-0.005=0.4025$.
The aggregate discrepancy is at most
$N^{0.265-0.4025+0.01+o(1)}$, more than sufficient in that proof.
The same conclusion holds for a free suffix of length at least $N/2$
with at least $\tfrac14 N^{-1/4}$ of each bit. In this case one can use
only the final half for choosing energy intervals, but use the **whole**
free suffix in the coefficient extraction. The original exponent
$-0.2975$ for the inverse multiplier still applies.

## 3. A growing initial segment without replacement

Take $t=\lfloor N/\log^4 N\rfloor$ and let $A$ denote the event
of no simple divisibility at $p<t/2$. It depends only on the first $t$
bits. Under either law in (1),
$$
\Pr(A)=(C(\alpha)+o_\epsilon(1))/\log N. \tag{5}
$$
For independent bits use (3). Under the fixed-size law give the
independent bits parameter $\alpha=r/N$ and condition on total $r$.
If the first $t$ bits have $j$ ones, the density multiplier is
$$
\frac{\Pr(\operatorname{Bin}(N-t,\alpha)=r-j)}
{\Pr(\operatorname{Bin}(N,\alpha)=r)}.
$$
For $|j-\alpha t|\le\sqrt t\log N$ this is $1+o_\epsilon(1)$ uniformly:
Stirling's formula gives the ratio of square-root factors tending to
one and the logarithmic penalty $O_\epsilon(t\log^2 N/N)=o(1)$ by
Taylor expansion of binary relative entropy about $\alpha$.
Outside this range the independent probability is at most
$2\exp(-2\log^2 N)$ by the elementary binomial tail bound. Even multiplying
by $N+1$, the reciprocal-mode bound, costs $o(1/\log N)$.
These estimates also hold with $t/2$ replaced by $t/8$ in the event.

## 4. Bridging intermediate primes

Let $B$ denote no simple divisibility for $N<p\le z$.
Under the fixed-size model of (1), the event that the suffix of
length $m$ has atypical proportion outside $[\epsilon/2,1-\epsilon/2]$
has probability $O_\epsilon((N+1)e^{-c_\epsilon m})$ by conditioning
independent bits on their total. Thus (4) and (5) give
$$
\Pr(A\cap B)=(C(\alpha)+o_\epsilon(1))N^{-\eta}. \tag{6}
$$

We must still account for all $t/2\le p\le N$. For a prime in this
range, absence of simple divisibility can fail only if $p\mid F$.
In the independent model
$$
\Pr(A,\ p\mid F)\ll_\epsilon 1/(p\log N).
$$
Indeed weaken $A$ to no simple hits below $t/8$, an event measurable
below $p/2$. Conditional on bits below $\lceil p/2\rceil$, the block
$[\lceil p/2\rceil,p)$ gives divisibility probability $O_\epsilon(1/p)$
by long-window mixing. Higher indices vanish modulo $p$. Apply (5)
with the weakened event.

For fixed size the event $A\cap\{p\mid F\}$ is measurable through
$\max(t,p-1)$, so the binomial density multiplier is at most
$O_\epsilon(\sqrt{N/(N-p+1)})$. This follows by Stirling at the mode
of the remaining binomial and at $r$ for the total; for $p\le t$ the
multiplier is bounded. This proves under **both** laws that
$$
\Pr(A,\ p\mid F)\ll_\epsilon \frac1{p\log N}\sqrt{\frac{N}{N-p+1}} .
$$
The sum of $\sqrt{N/(N-p+1)}/p$ over $t/2\le p\le N$ tends to zero.
Up to $N-N/\log N$ use Mertens' estimate giving
$O(\sqrt{\log N}\log\log N/\log N)$. For the remainder sum over all
integers, giving $O(1/\sqrt{\log N})$.

For $p\le N-m$ the intersection just bounded is measurable through
$N-m$. Keep $B$ by applying (4), at a multiplicative cost
$O_\epsilon((\log N)N^{-\eta})$ on the typical suffix count. The
atypical event is charged just once. Thus these primes cost
$o_\epsilon(N^{-\eta})$ in (6). For $N-m<p\le N$ ignore $B$, and sum
the last display directly over integers to get
$O_\epsilon(\sqrt{m/N}/\log N)=o(N^{-\eta})$. This proves (1).
No fixed-size version of the small-prime mixing lemma is needed.

## 5. Uniformity up to the two endpoints

For $r$ or $N-r$ below $N^{3/4}$, the endpoint argument in
[Section 1 of the uniform cardinality note](UNIFORM_CARDINALITY.md)
is a simple-prime obstruction. The sparse case uses primes at most
the least index, and the dense case uses 11. Thus the probability of
$G_N$ is $O(N^{-1/4})$ there, for sufficiently large $N$.

For $N^{3/4}\le r\le N-N^{3/4}$ expose $n=\lfloor N/2\rfloor$ bits.
With probability $1-O(N^{-2})$ both halves contain a fraction at least
$\tfrac14 N^{-1/4}$ of either bit, by the same binomial conditioning
and the elementary binomial tail bound. On the first half use
the no-simple-hit event for $p\le n/4$, required for $G_N$. Conditional
on its cardinality, this half is a uniform subset. Section 3 of
[the uniform cardinality proof](UNIFORM_CARDINALITY.md) bounds this
event by $O(1/\log N)$: that proof only requires avoidance of the
interior primes up to $n/4$, **together with** its endpoint event on
the initial bits. We check the endpoint event explicitly. At the dense
endpoint it is necessary because 11 is tested. At the sparse endpoint,
if the least index is at most $Y/2$, all primes in the five-position
argument are at most $Y/2<n/4$. Otherwise the endpoint event already
allows the empty initial segment. If the bias falls outside the
central range of that proof, the original endpoint argument requires
one adjustment: a least index above $n/4$ may not be detected by the
test. Its probability in this half is at most
$(1-\lfloor n/4\rfloor/n)^{nN^{-1/4}/4}$ under the typical count,
which is negligible. Thus the bound holds for every typical count.

Conditional on the first half, (4) in its half-length form bounds
avoidance above $N$ by $O((\log N)N^{-\eta})$. Multiplying and adding
the atypical error proves (2).

## Finite controls

The [companion code](../experiments/joint_sieve_controls.py) checks
density change under fixed-size conditioning and the event split on
small finite instances. It does not certify asymptotic convergence.
