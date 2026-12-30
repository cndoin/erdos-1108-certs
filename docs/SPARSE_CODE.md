# Sparse and nearly full prefixes at a fixed minimum

Paper proof for review. The external input is a theorem about primes
in short intervals. [SparseCode.lean](../spectral/SparseCode.lean)
proves two finite coding steps.

Fix the least factorial index $m$. Among the $m$ bits from $m+1$ to
$2m$, mark either the selected positions or the omitted positions,
consistently throughout. Let $P_m(r)$ be the fraction of the
$\binom mr$ patterns of exactly $r$ marks that can extend, with any
finite choice of higher indices, to a powerful sum. The bounds hold
for either marking.

1. For every fixed $\beta<13/15$ there exists $c>0$ such that
   $P_m(r)\le m^{-cr}$ for $1\le r\le m^\beta$ and all sufficiently
   large $m$. Examples of admissible $(\theta,c,\beta)$ appear below.
2. For every $1\le r=o(m)$,
   $P_m(r)\le(5/7+o(1))^r$.

These are uniform upper bounds at fixed $m$. Even a small fraction can
correspond to many possible prefixes. The finiteness problem remains open.

## 1. One missing mark

Choose cutoffs $t=2p$ for primes $m/2<p\le m$. Then $p$ divides every
term and a powerful sum must vanish modulo $p^2$. Terms from $t$ on
already vanish there. Choose disjoint blocks, each ending just before
its cutoff and starting at or beyond the preceding cutoff. We allow
holes within each block and treat them as outside positions. After
fixing these outside bits and processing the blocks in order, the marks
in a block $I$ must satisfy one equation
$$
\sum_{i\in T} w_i\equiv a\pmod p,\qquad T\subseteq I,\quad
w_i=i!/p\bmod p .
$$
For omitted positions subtract the target from the full block sum.
The target can change at each node of this enumeration.

Suppose the $w_i$ are distinct. Delete the least index of any nonempty
$T$ in the fibre. Given the remainder, the missing residue is known
and so is the deleted position. With $d=|I|$ and $z\ge0$ this gives
$$
\sum_{T\text{ in fibre}}z^{|T|}
\le 1+z(1+z)^d. \tag{1}
$$
The initial one allows the empty word. This is `sparse_delete` and
`sparse_weight` in Lean for rational $z$ and arbitrary cancellative
additive commutative monoids.

## 2. Choosing the primes

Fix $2/15<\theta<1/2$ and put $L=\lceil m^\theta\rceil$.
Write $\mu(\theta)$ for the exceptional-set exponent of
[Gafni and Tao, Theorem 1.2](https://arxiv.org/pdf/2505.24017#page=4).
In particular, on $[m/2,m]$ all but a set of real measure
$\le m^{\mu(\theta)+o(1)}$ of the starting points $x$ have
$$
\sum_{x<n\le x+x^\theta}\Lambda(n)\ge x^\theta/2.
$$
Here and below an upper bound for $\mu$ may be used in its place.
The contribution from powers of exponent at least two is
$O(\log^2 m)$ in any such interval. For each exponent there is at most
one such power for large $m$, by the spacing of consecutive powers.

Partition $(m/2,m]$ into cells of length $4L$, ignoring a final partial
cell. A cell is good if it contains at least $L/(10\log m)$ primes.
For a bad cell, the first $L$ units of possible starting points are
exceptional: the short intervals lie inside the cell and
$x^\theta/2>L/5$ for large $m$. Thus the total length of bad cells is
$\le m^{\mu(\theta)+o(1)}$.

For a prime $p$ in a good cell let $R_p$ count the pairs of equal
weights among the last $16L$ indices before $t=2p$. All these indices
are between $p$ and $2p-1$. For a pair $t-j<t-i$ the collision requires
$$
p\mid (-1)^{j-i}\frac{(j-1)!}{(i-1)!}-1,\qquad 1\le i<j\le16L .
$$
This fixed integer is nonzero, including for $i=1,j=2$ where it is
$-2$. Its absolute value is at most $1+(16L)!$, giving $O(L)$ possible
prime divisors above $m/2$. Therefore $\sum_p R_p=O(L^3)$.
In each good cell choose a prime minimizing $R_p$. Summed over the
chosen primes the loss is at most $O(L^2\log m)$, by averaging within
each cell.

For each pair of consecutive good cells with chosen primes $p<q$,
take the block $[2p,2q-1]$ belonging to $q$, restricted to $(m,2m]$.
Use only pairs of adjacent cells in the original partition. Its length
is at most $16L$. If a residue repeats, keep one position of that
residue and move the others outside, costing at most $R_q$ positions.
There are $O(m/L)$ blocks, and the number $U$ of outside bits satisfies
$$
U\ll L + m^{\mu(\theta)+o(1)}+L^2\log m. \tag{2}
$$
Indeed, before removing duplicates, a run of good cells misses at
most its first and last doubled cells. There are at most one more
runs than bad cells, and the leftover cell also costs $O(L)$.

## 3. From the generating function to probabilities

Take any $c$ with
$$
0<c<\min(\theta,1-2\theta,1-\mu(\theta)),\qquad
1\le r\le m^{1-\theta-c}.
$$
Use $z=r/m^{1-c}$, so $zL=O(1)$. Each block has weighted mass
$\le 1+O(z)$ by (1). Repeated summation starting with the last block,
using the same bound at every branch, shows
$$
\binom mr P_m(r)z^r\le (1+z)^U(1+O(z))^{O(m/L)}
\le\exp(o(r)).
$$
The last step follows from (2) and $c<\theta$. Since
$\binom mr\ge (m/r)^r$, this proves
$P_m(r)\le m^{-cr}\exp(o(r))$. With the strict inequalities above
we can take a slightly larger gain $c'$ if $r$ is capped by a
slightly smaller exponent. At the endpoint $r\le m^{1-\theta-c}$
we can instead multiply $z$ by a fixed factor of two. This only changes
the absolute bound on $zL$, and absorbs $\exp(o(r))$, proving
$P_m(r)\le m^{-cr}$ throughout the displayed range.

Here are explicit choices.

| $\theta$ | $c$ | $\beta=1-\theta-c$ |
|---:|---:|---:|
| 0.14 | 0.003 | 0.857 |
| 0.20 | 0.030 | 0.770 |
| 0.25 | 0.050 | 0.700 |
| 0.30 | 0.075 | 0.625 |
| 0.35 | 0.088 | 0.562 |
| 0.40 | 0.097 | 0.503 |
| 0.42 | 0.114 | 0.466 |
| 0.44 | 0.118 | 0.442 |

For clarity, use the following coarse envelope of
[Table 1 in Gafni and Tao](https://arxiv.org/pdf/2505.24017#page=3).
The entries give successive right endpoints $s$ starting at zero,
and upper bounds $u$ for $A(\sigma)$ on the respective intervals.
For $\sigma<1/2$ the trivial zero count suffices.

| $s$ | $4/5$ | $7/8$ | $9/10$ | $23/25$ | $47/50$ | $19/20$ | $23/24$ | $1$ |
|---|---|---|---|---|---|---|---|---|
| $u$ | $30/13$ | $15/8$ | $12/7$ | $3/2$ | $27/20$ | $6/5$ | $11/10$ | $1$ |

In Theorem 1.2 discard intervals with $(1-\theta)u<1$ by taking
the theorem's auxiliary epsilon small. On all remaining intervals
$$
1-\mu_{2,\sigma}(\theta)\ \ge\ (1-s)(2-(1-\theta)u)>0.
$$
This proves $\mu(\theta)<1$ throughout our range. Letting $\theta$
approach $2/15$ from above and taking $c$ small proves the assertion
for every $\beta<13/15$. [The checker](../experiments/sparse_code.py)
verifies the parameter inequalities over the rationals for the given
envelope and tests (1) and deletion on actual factorial residues.

## 4. All sublinear weights

For any fixed $b>0$ take the prime windows of length
$D=\lfloor b\log m\rfloor$ from [Prefix lists](PREFIX_LIST.md).
Keep the last bit external as in that proof. With $d=D-1$, choose
a fixed $0<\delta<1/2$ so small that
$b(H(\delta)+\delta\log 2)<1$, where
$H(x)=-x\log x-(1-x)\log(1-x)$. The number of nonzero signed vectors
of weight $\le\delta d$ is at most
$\exp((H(\delta)+\delta\log 2)d+o(d))$. All their integer sums are
nonzero by the same doubling argument. Removing their large prime
divisors thus discards $o(m/\log m)$ primes.

In each truncated block there is at most one admissible word with
$\le\delta d/2$ marks. This also holds for omissions, since the
Hamming distances agree. The weighted sum over a block for $0<z<1$
is at most $1+2^d z^{\delta d/2}$. By the same dyadic pair estimate
with $B=3.5$ and ordinary Cauchy–Schwarz, the covered proportion is
at least $b/(2+3.5b)+o(1)$. Therefore for every fixed $v>5/7$ we
can first take $b$ sufficiently large to leave at most $vm$ outside
bits for all sufficiently large $m$.

For $r\to\infty$, $r=o(m)$, set $z=r/(vm)$.
The total list factor over the blocks is $1+o(1)$ since
$2^d z^{\delta d/2}=m^{-\omega(1)}$. Hence
$$
\binom mr P_m(r)\le (1+o(1))z^{-r}\exp(r).
$$
By Stirling, $\binom mr=(em/r)^r\exp(o(r))$, giving
$P_m(r)\le(v+o(1))^r$. Let $v\downarrow5/7$. Bounded positive
$r$ are already covered by Section 3.
