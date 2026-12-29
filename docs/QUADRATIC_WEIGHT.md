# A quadratic sieve weight for powerful sums

**Status.** Analytic proof draft for independent review. This strengthens
the upper bound for actual powerful sums. It does not extend the
asymptotic in the [joint sieve](JOINT_SIEVE.md) to the new cutoff.

## Claim

Let $F$ be the sum of the factorials indexed by a uniform $r$-subset
of $[1,N]$. Uniformly for $1\le r\le N$,
$$
            \Pr(F\ \text{powerful})\ll N^{-3/100}.           \tag{1}
$$
In particular the number of powerful sums represented by words of
length $N$ is $O(2^N N^{-3/100})$. This still permits infinitely many
such sums.

The [endpoint estimate](UNIFORM_CARDINALITY.md) gives
$O(\theta)$ when $\theta=\min(r/N,1-r/N)$ is small, also handling
$r=N$. This uses the cited result about primes in short intervals.
It therefore suffices to treat $\theta\ge N^{-0.030}$.
We prove in this range that, uniformly in any fixed integer shift $b$,
$$
 \Pr(p\not\parallel F+b\ \text{for all }N<p\le z)
 \le N^{-0.031+o(1)},\qquad z=\exp(N^{0.044}).               \tag{2}
$$
This also holds for independent bits at common parameter $\alpha$
with $\min(\alpha,1-\alpha)\ge N^{-0.030}$.
Only $b=0$ is used for (1).

## 1. Distribution needed from the nested collision argument

Use $k=\lfloor0.015\log N\rfloor$, $K=2k$, $D=z^K$ and let
$\mathcal M$ contain all integers $2\le m\le D$ composed of at most
$K$ primes in $(N,z]$, with multiplicity. The needed estimate is
$$
 \sum_{m\in\mathcal M}\max_{u\bmod m}
    |\Pr(F\equiv u\bmod m)-1/m|\le N^{-0.074+o(1)}.          \tag{3}
$$

Here are the parameter changes to
[Sections 2–4 of the nested collision proof](NESTED_COLLISION_SIEVE.md).
Keep its frequency reduction, auxiliary weights, profile classes and
$W_i$. Take
$$
 J=\left\lfloor\log_2(N^{0.044}/\log N)\right\rfloor,\quad
 R=\lfloor N^{0.05}\rfloor,\quad L_i=44W_i,\quad L=44K2^J .
$$
The symbol $R$ is the auxiliary digit alphabet. The normalized
nonzero difference of two strings of length $L_i$ is bounded by
$R N^{2L_i}\le N^{89W_i}$ when $W_i\ge1$. The diagonal contribution
is at most $N^{2W_i}R^{-44W_i}\le1$ for large $N$, as
$44(0.05)>2$. The recursion therefore uses
$M_i=\lfloor89W_i/2^i\rfloor$ and the sum of these costs is at
most $178\sum_i n_i$. For a profile with $j=\sum_i n_i>0$ the
product of the binomial counts is at most
$\binom{179j}{j}\le(179e)^j<\exp(6.2j)$. Including the number of
profiles and the recurrence factor, the collision sum on every
complete interval is bounded by
$$
  (K+1)2^{K+J+1}\exp(6.2K)\le N^{0.251+o(1)}
$$
since $0.030(6.2+0.7)+0.044=0.251$.

With $T=4\log D/\theta$ one has $T\le N^{0.074+o(1)}$,
$L\le N^{0.044+o(1)}$. The inverse of the amplification multiplier
$\lfloor\sqrt N/(1000 R L\sqrt T)\rfloor$ is at most
$N^{-0.369+o(1)}$, since $0.5-0.05-0.044-0.037=0.369$.
The frequency reduction loses at most $1+\log D=N^{0.044+o(1)}$.
Thus (3) follows from $0.251-0.369+0.044=-0.074$.
The parameters still give $2L=o(N)$, $R<N$ and an amplification
multiplier tending to infinity. All estimates are for the original
bits, with auxiliary digits used only to count frequencies.

## 2. The quadratic weight

Write $\mathcal P=\{p:N<p\le z\}$ and $X_p=\mathbf1_{p\mid F+b}$.
Compare these indicators with independent Bernoulli variables of
means $1/p$, using $\mathbb E_0$ for expectation in that model.
Define
$$
 Z_p=\frac{1-pX_p}{p-1},\qquad
 U=\sum_{\substack{I\subseteq\mathcal P\\ |I|\le k}}\prod_{p\in I} Z_p,
 \qquad
 G=\sum_{\substack{I\subseteq\mathcal P\\ |I|\le k}}
          \prod_{p\in I}\frac{1}{p-1}.
$$
Under the independent model $\mathbb E_0 Z_p=0$ and
$\mathbb E_0 Z_p^2=1/(p-1)$. Orthogonality gives $\mathbb E_0 U^2=G$.
If all $X_p=0$, then $U=G$, so $U^2/G^2$ majorizes this event
pointwise and has independent mean $1/G$.

For the actual model expand $U/G$ in squarefree monomials in $X_p$.
The coefficient for $S$ of size at most $k$ has absolute value
$$
 \left(\prod_{p\in S}\frac{p}{p-1}\right)
 \frac{\sum_{I\subseteq\mathcal P\setminus S,\,|I|\le k-|S|}
                  \prod_{p\in I}1/(p-1)}{G}
 \le (1+1/N)^k.
$$
After squaring and using $X_p^2=X_p$, the coefficient for a set of
size $h\le K$ is bounded by $3^h(1+1/N)^{2k}$, since each element
is in the first factor, the second, or both. The constant term
cancels upon subtracting expectations. Each nonempty support
corresponds to a different modulus $m=\prod_{p\in S}p\in\mathcal M$,
and the monomial tests the single residue $-b\bmod m$.
Thus by (3)
$$
 \Pr(X_p=0\text{ for all }p)\le
 \mathbb E[(U/G)^2]\le G^{-1}+ N^{-0.041+o(1)}                 \tag{4}
$$
where the expectation is of the square, and we used
$0.030\log3<0.033$.

## 3. Main term and double divisibility

Let $\mu=\sum_{p\in\mathcal P}1/(p-1)=(0.044+o(1))\log N$ by
Mertens' theorem. In $k$ independent draws with probabilities
$1/((p-1)\mu)$ the chance of any repetition is at most
$\binom{k}{2}/(N\mu)=o(1)$. The contribution of sets of size
exactly $k$ to $G$ is therefore $(1-o(1))\mu^k/k!$. Stirling gives
$$
 \log G\ge
 \big(0.015(1+\log(44/15))+o(1)\big)\log N,
 \qquad 0.015(1+\log(44/15))>0.031.
$$
Finally the probability of any $p^2\mid F+b$ in the tested interval
is at most $\sum_{p>N}1/p^2+N^{-0.074+o(1)}$ by (3) since all these
squares belong to $\mathcal M$ for large $N$. Combining with (4)
proves (2), hence (1).

[Finite checks](../experiments/quadratic_weight_controls.py) expand the
weights over all subsets of small prime sets, verify both expectation
comparisons with rational arithmetic and check the parameter margins.
They do not establish uniform asymptotics.

[Two Lean lemmas](../lean/AuditQuadratic.lean) check the finite
second-moment identity assuming pairwise orthogonality, and the
pointwise square majorant after summing with nonnegative weights.
The independent moment inputs, discrepancy estimate and asymptotics
are separate paper arguments. Run `lake env lean AuditQuadratic.lean`
from the prepared Lean project.
