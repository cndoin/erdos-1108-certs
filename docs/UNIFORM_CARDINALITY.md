# A simple-factor bound uniform in the number of chosen indices

**Status.** Analytic research draft for independent review. This is a proposed
consequence of the [simple-prime sieve](SIMPLE_PRIME_SIEVE.md) with biased
bits and a separate argument at the two extremes of the bias. No height
conjecture is assumed. No Lean formalization is claimed.

**Theorem.** Choose $S$ uniformly among the $r$-element subsets of $[1,N]$,
$1\le r\le N$. Write $F=\sum_{j\in S}j!$. Uniformly in $r$ the probability
that $F+u(N+1)!$ is powerful for **some** nonnegative integer $u$ is
$$
\ll\frac{1}{\log(2N)}. \tag{1}
$$
In particular the same upper bound holds for the probability of a
powerful sum with any finite suffix beyond $N$, or for a perfect power
of any exponent at least two. The assertion is about a fraction within
each cardinality, not finiteness of the exceptional sets. The empty
prefix must be excluded from the proof.

For the original sum alone a more precise upper bound is
$$
\ll \min\left\{\frac rN,1-\frac rN,\frac1{\log(2N)}\right\}
\quad(N\ge21). \tag{2}
$$

## 1. Two restrictions on the first bits

If every index from 1 through 21 is used, the sum is congruent to 11
modulo $121$, by direct addition. No higher term affects this congruence.
The union bound therefore gives probability at most $21(1-r/N)$ for
$N\ge21$.

There exists an absolute $m_0$ such that at least five terms must be
selected in $[m,m+m^{3/4}]$ if the least index is $m\ge m_0$ and the
sum is powerful. More precisely, when this interval lies in $[1,N]$
the assertion holds even with any multiple of $(N+1)!$ added. For the
unextended sum it holds even if the interval runs past $N$.

To prove this, let $\beta_j=3/5+3(j-1)/100$ for $1\le j\le4$.
Inductively, given $j$ indices starting at $m$ whose last is $n_j$,
take primes in
$$
(n_j/2,n_j/2+m^{\beta_j}].
$$
At the first step $n_1=m$. Subsequently we have
$n_j-m\le 2(j-1)m^{\beta_{j-1}}$. The interval is contained in
$(m/2,m]$ and its prime log weight is $\gg m^{\beta_j}$, by the
prime number theorem in short intervals, for example
[Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3)
with a fixed $\varepsilon=1/100$. For $j=1$ the normalized prefix is 1.
For $j>1$ its logarithm is
$$
\log\left(\sum_{i\le j} n_i!/m!\right)
 \le\log j+(n_j-m)\log n_j=o(m^{\beta_j}).
$$
Some prime $p$ in the interval does not divide that prefix. Since
$v_p(m!)=1$, the sum has order one at $p$ unless another selected
index is less than $2p$. Thus $n_{j+1}-m<2j m^{\beta_j}$. In all four
steps $2p\le m+8m^{69/100}<m+m^{3/4}$ for large $m$, so the putative
external multiple cannot change the test when the interval fits. This
proves the restriction. This use of a least block follows the
[Brindza–Erdős method](https://doi.org/10.1017/S1446788700033255).

Write $\alpha=r/N$. For the unextended sum, $\Pr(m<m_0)\le m_0\alpha$.
For larger $m$ take the union over sets of five specified positions,
the first equal to $m$ and the other four in the interval. There are
at most $m^3$ choices at each $m$. For $r\ge5$ the probability of
including specified positions is at most $\alpha^5$. Conditional on
this, the remaining $r-5$ positions avoid the first $m-1$ with
probability at most $\exp(-(r-5)(m-1)/(N-5))$ for $N>5$, by sampling
without replacement. For $r\ge10$ the total is bounded by
$$
\alpha^5\sum_{m\ge1}m^3 e^{-\alpha(m-1)/2}\ll\alpha.
$$
For $5\le r<10$ use $\alpha^5 O(N^4)=O(\alpha)$; for $r<5$ this event
is empty. For arbitrary extensions add the probability that the
interval runs beyond $N$. This requires all selected positions to
lie in the last $\lceil N^{3/4}\rceil$ places, with probability
$O(N^{-1/4})$ since $r\ge1$. We have proved both endpoint estimates.

## 2. Conditional sieve with bias

Now use independent bits of parameter $\alpha$ and put
$\theta=\min(\alpha,1-\alpha)>0$. Consider dyadic $Y<Z$, $2Z\le N$,
with $\log Y\ge C_0/\theta$ for a sufficiently large absolute $C_0$.
**For every fixed assignment of bits below $Y$**, the probability
that no interior prime in the blocks $X=Y,2Y,\ldots,Z/2$ divides
$F$ exactly once is
$$
\ll \log Y/\log Z. \tag{3}
$$
Interior means $X+\lceil X^{9/10}\rceil\le p<2X$ as in the companion
proof. Constants here and below are independent of $\theta$.

To see this, the absolute value of a single Bernoulli Fourier factor is
$$
\sqrt{1-4\alpha(1-\alpha)\sin^2(\pi t)}
 \le e^{-4\theta\|t\|^2}.
$$
Thus long-interval mixing in Section 1 of the companion proof has
error $O(\exp(-c\theta X^{1/10}))$. This is smaller than any fixed
power of $1/X$ asymptotically since $\theta^{-1}\le\log X$.
The level-set proof of (4) there now integrates against
$4\theta e^{-4\theta t}$, giving the bound
$$
1/q+O(\theta^{-1/2}R/L^{5/2}+e^{-c\theta L})
$$
for concentration on $L$ terms. In particular this is
$1/q+O(\theta^{-3/2}R/L^{5/2})$ since $R\ge L$.

We spell out the dependence in the pair estimate. For near gaps
$L\le q-p<2L$, the diagonal part can be capped by probability one,
leaving
$$
1/q+O\left(\min(1,\theta^{-3/2}L^{-3/2})
  +\theta^{-3/2}(R_q(2L)-2L)/L^{5/2}\right).
$$
Indeed the original probability is bounded both by one and by the
uncapped sum of nonnegative quantities. For $L\le X^{12/25}$ apply the
prime-pair estimate (7) of the companion proof. Including the factor
$O(1/X)$ for the earlier prime, the capped part summed over dyadic
$L$ is
$$
\ll\frac{1}{\log^2 X}\sum_{L\ {\rm dyadic}}
       \min(L,\theta^{-3/2}L^{-1/2})
\ll\frac{1}{\theta\log^2 X},
$$
by splitting at $1/\theta$. The off-diagonal cost at these scales is
$O(\theta^{-3/2}X^{-7/25})$ by (5) there. For larger near gaps use
the uncapped estimate and (6) there for a total
$O(\theta^{-3/2}X^{-3/100}\log X)$. Both errors are negligible since
$\theta^{-1}\le\log X$. The $1/q$ terms and far gaps still cost
$O(1/\log^2 X)$. Thus conditional on the earlier blocks, interior
avoidance of divisibility costs at most
$$
\prod_{X\le p<2X}(1-1/p)\left(1+O(1/(\theta\log^2 X))\right).
$$
The product of all correction factors is at most
$\exp(O(1/(\theta\log Y)))=O(1)$. An interior double hit has
probability $O(1/p^2)$ uniformly in earlier bits, using the fresh
intervals $[X,p)$ and $[p,2p)$ as before. For the largest interior
hit, if double, retain the later avoidance factors starting at
$\min(4X,Z)$. The added probability divided by $\log Y/\log Z$ is
$\ll\sum_X X^{-1}\log(4X)/\log Y=O(1/Y)$, over dyadic $X$.
This proves (3).

## 3. Paying for the bias and conditioning on cardinality

If $\theta\le 8C_0/\log N$, the endpoint estimates suffice, including
the possible $O(N^{-1/4})$ exception for extensions. Otherwise choose
$Y$ the least power of two at least $\exp(C_0/\theta)$ and $Z$ the
largest power of two at most $N/4$. For large $N$, $Y\le2N^{1/8}<Z$.
Increase the absolute constant $C_0$ if necessary to ensure $Y>42$.

Under the independent law there is a necessary event depending only on
bits below $Y$ with probability $\ll\theta$:

* For $\alpha\ge1/2$, use a missing position among the first 21.
* Otherwise allow no chosen index through $Y/2$, with probability at
  most $\exp(-\alpha Y/2)\ll\alpha$, or a least index below $m_0$,
  with probability at most $m_0\alpha$. In the remaining case
  $m_0\le m\le Y/2$ the five-position restriction fits below $Y$.
  Its probability is at most
  $\alpha^5\sum_{m\ge1}m^3(1-\alpha)^{m-1}\ll\alpha$.

Intersect this event with interior avoidance of simple primes.
From (3) the probability is $\ll\theta\log Y/\log Z\ll1/\log N$.
Every obstruction used here survives addition of a multiple of
$(N+1)!$, since $2p\le2Z$ for tested primes.

Finally the intersection depends only on the first $\lfloor N/2\rfloor$
bits. For any such event the cost of conditioning on exactly $r$
selected bits is bounded by
$$
\frac{\max_k\Pr(\operatorname{Bin}(\lceil N/2\rceil,\alpha)=k)}
{\Pr(\operatorname{Bin}(N,\alpha)=r)}\ll1 .
$$
This follows from Stirling's inequalities at the binomial mode and
$r=N\alpha$, since $N\theta\to\infty$ in the present range. The
conditional law is uniform on the $r$-subsets. Together with Section 1
this proves (1) and (2), increasing constants for bounded $N$.
