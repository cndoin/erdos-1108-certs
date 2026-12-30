# Adding several gaps with no restriction on the remaining indices

**Paper proof for review using an external higher abc input.** Measure each gap as a fraction of the actual span $W=N-m$ from minimum to maximum. We give a restriction valid also for **infinitely many limiting positions**, and a finite collection of possible near-equalities of factorial products when the restriction fails without the independence condition.

With a sparsity condition, the [polynomial avoidance argument](SPARSE_GAPS.md) removes the rational independence requirement for every finite selection of gaps.

## 1. A restriction on limiting sets

Let $F$ be a signed sum of distinct positive-index factorials, $N\to\infty$, with $W\gg N/\log N$. The width hypothesis is automatic for powerful absolute values by [the span estimate](SMALL_RELATIVE_SPAN.md#1-lower-bound-for-the-span). Put
$$
 H_*=\log(N!/m!)\sim W\log N,\qquad L=|F|/m!,\qquad \log L=H_*+o(1).
$$
Suppose the sets of positions $(i-m)/W$ converge in Hausdorff distance to a closed set $E\subseteq[0,1]$. It contains 0 and 1. Among complementary intervals $(a_j,b_j)$ of $E$, select any finite collection such that the numbers $1-a_j$ are linearly independent over $\mathbb Q$. Put $G(E)$ equal to the supremum of the sums of lengths of such collections, including the empty one.

We prove
$$
                     \liminf\frac{\log\operatorname{rad}(L)}{H_*}
                         \ge G(E).                                    \tag{1}
$$
Here $\operatorname{rad}$ is the product of distinct prime divisors. The gap test does not require any restriction on the position set inside the remaining blocks. For example, the two gaps $(0,1/3)$ and $(\sqrt2/3,4/5)$ already contribute more than $1/2$ if both occur, even though neither alone is that long.

In particular, if $W\log N/N\to\infty$, then
$$
 \begin{aligned}
 |F|\text{ powerful}&\implies G(E)\le 1/2,\\
 |F|\text{ a }q\text{-th power}&\implies G(E)\le 1/q .
 \end{aligned}
$$
If the exponents tend to infinity then $E=[0,1]$. If **all** gap deficits $1-a_j$ are independent, then $G(E)=1-|E|$ with $|E|$ Lebesgue measure. In the large-span case a powerful sequence of this kind requires measure at least $1/2$. A perfect-power sequence of fixed exponent $q$ requires at least $1-1/q$.

## 2. The higher abc input

We use the rational specialization of [OpenAI, sharp higher abc, Theorem B](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L9-L25), with both fields $\mathbb Q$, ratio degree one and relative ramification zero. The external declaration passed a [separate local Lean rebuild and axiom check](HEIGHT_REPLAY.md#local-result). The specialization here is on paper. For $t\ge1$ fixed and each $\epsilon>0$, there is a nonzero homogeneous rational polynomial $P$ in $t+1$ variables such that, for nonzero integers $B_0,\ldots,B_t$ with nonzero sum $F$, outside $P(B)=0$,
$$
             \log(|F|/g)\le(1+\epsilon)
                   \log\operatorname{rad}\left(|F/g|\prod_{i=0}^t |B_i/g|\right)+O(1),
                 \qquad g=\gcd_i |B_i| .                              \tag{2}
$$
Indeed use the zero-sum tuple $(B_0,\ldots,B_t,-F)$. After removing $g$ its height is the log of the maximum absolute value, and at every prime some coordinate has order zero. For $t=1$ take $P=1$. The one-gap argument is related to [the earlier abc note](STAGE4_ABC_AND_OPEN_FRONTIER.md).

## 3. Cutting at the chosen gaps

Order the selected intervals from left to right. For each one choose the two successive indices $u_j<v_j$ straddling its midpoint in normalized coordinates. By Hausdorff convergence their normalized positions tend to $a_j,b_j$ respectively. The cuts are distinct eventually, even for gaps with a shared endpoint. They produce $t+1$ nonempty blocks with index extremes $s_i,z_i$, where $s_0=m$, $z_t=N$, $z_{j-1}=u_j$, $s_j=v_j$ for $1\le j\le t$. Use $B_i$ for their signed sums.

A block has $s_i!\mid B_i$ and $|B_i|\le2z_i!$. All primes dividing $N!/m!$ together cost $o(H_*)$, by the binomial bound in [the span estimates](SMALL_RELATIVE_SPAN.md#1-lower-bound-for-the-span). Write $g=m!g'$. For the first block count its normalized radical at cost at most $\log(2z_0!/m!)-\log g'$. For the remaining blocks, outside the primes of $N!/m!$, use the positive integers $|B_i|/s_i!$ to cover their normalized prime supports. Finally $|F/g|\mid L$. Thus the log radical in (2) is at most
$$
      H_* - D -\log g'+\log\operatorname{rad}(L)+o(H_*),
      \qquad D=\sum_{j=1}^t \log(v_j!/u_j!).
$$
The left side is $H_*-\log g'+o(1)$. When $P(B)\ne0$ this yields
$$
                  \log\operatorname{rad}(L)\ge D-\epsilon H_* -o(H_*). \tag{3}
$$
This accounting keeps the full gcd saving, even for an exceptionally large common factor. Uniformly for any subinterval the error in replacing the corresponding log factorial ratio by its length times $\log N$ is at most $W\log N-H_*=o(H_*)$. Hence $D/H_*\to\sum_j (b_j-a_j)$.

For each $z_i\to\infty$, factorial dominance gives $\log|B_i|=\log(z_i!)+o(1)$. For a bounded block maximum the log error is bounded. Thus the normalized log sizes of $B_i/N!$ tend to $a_{i+1}-1$ for $i<t$, and to zero for $i=t$, in units of $H_*$. The independence hypothesis separates the weights of **all distinct monomials of a fixed total degree**. For any fixed $\epsilon$, a unique term of the homogeneous polynomial dominates, so $P(B)\ne0$ eventually. Apply (3), let $\epsilon$ decrease to zero and take the supremum over finite selections. This proves (1).

For $p>N$ every factor of $L$ retains exactly its order in $F$. All primes through $N$ cost $O(N)=o(H_*)$ in the large-span case. This gives the stated consequences, including varying exponents. More generally
$$
                \liminf\frac{\sum_{p>N,\ v_p(F)=1}\log p}{H_*}
                  \ge 2G(E)-1
$$
holds even without assuming powerfulness, since primes of higher order cost at most half their log contribution with multiplicity.

## 4. When the width is comparable to $N/\log N$

Suppose $W\log N/N\to c\in(0,\infty)$, so $m\sim N$. For powerful $|F|$ the order-one primes of $L$ are all at most $m$. Hence $G(E)\le(1+1/c)/2$ by (1). For a fixed $q$-th power there is a sharper formula,
$$
           G(E)\le\frac1q+\frac{\log q}{qc}.                            \tag{4}
$$
Write $r_p$ for the least nonnegative residue of $-v_p(m!)$ modulo $q$. Then $L=J y^q$ for an integer $y$, where $J=\prod_{p\le m}p^{r_p}$. Consequently
$$
         \log\operatorname{rad}(L)\le \frac{\log L}{q}
           +\sum_{p\le m,\ r_p>0}(1-r_p/q)\log p.
$$
By [the residue sums](SMALL_RELATIVE_SPAN.md#3-the-cost-of-multiplying-back-by-the-factorial) the last sum is $(N/q)(\sum_{s=1}^{q-1}s\sigma_s+o(1))=(N/q)(\log q+o(1))$. This proves (4). We also have
$$
                   c\ge A_q:=\sum_{s=1}^{q-1}(q-s)\sigma_s
$$
by $J\mid L$. Thus for **any span**, taking subsequences for $W\log N/N$, a fixed $q$-th power requires
$$
                G(E)\le \frac{\sum_{s=1}^{q-1}\sigma_s}{A_q}.
$$
For $q\ge3$ the right side is strictly below one. For squares the width-independent bound is only one.

## 5. A finite restriction even at dependent positions

Fix the number $t$ of selected gaps and a margin $\delta>0$. Consider arbitrary cuts, without requiring a limiting set or any independence. Require $W\ge c_0N/\log N$ with $c_0>0$ fixed and
$$
                      D-\log\operatorname{rad}(L)>\delta H_* .
$$
For all sufficiently large $N$, the $t$ left endpoints $u_1,\ldots,u_t$ must obey
$$
             \left|\sum_{j=1}^t h_j\log(u_j!/N!)\right|\le C            \tag{5}
$$
for some nonzero integer vector $h$ in a **fixed finite list**, with fixed $C$. Indeed (3) with $\epsilon<\delta/2$ forces $P(B)=0$. Among its nonzero terms, the largest in magnitude is at most the number of other terms times the second largest. Subtract the corresponding log magnitudes. The coefficients are fixed, $\log|B_i|-\log(z_i!)$ is uniformly bounded by factorial dominance, and the exponent difference has sum zero by homogeneity. This gives (5). If the polynomial is a monomial, the cut condition is impossible.

At each fixed $N$, there are only $O_{t,\delta,c_0}(N^{t-1})$ such tuples of left endpoints. For each vector, fix all but a coordinate with $h_j\ne0$. Consecutive log factorials at positive indices are separated by at least $\log 2$, so only a bounded number of choices remain. This counts endpoint patterns, **not** all choices within the blocks.

For two selected gaps there is a useful consequence even if the two limiting deficits have rational ratio. Assume
$$
      u_1=\alpha N+o(N/\log N),\qquad u_2=\beta N+o(N/\log N),
            \quad 0\le\alpha<\beta<1 .
$$
Then (5) is impossible. On fixing $h$ on a subsequence, Stirling first requires $h_1(\alpha-1)+h_2(\beta-1)=0$, and then
$$
                  h_1\alpha\log\alpha+h_2\beta\log\beta=0
$$
with $0\log0=0$. The points of the strictly convex graph $x\log x$ at $\alpha,\beta,1$ are not collinear. Thus the sum of the two gaps, divided by the actual span, is bounded above by $\log\operatorname{rad}(L)/H_*+o(1)$ in this case as well. The remaining cases include dense limiting support and sequences tracking a factorial product relation within bounded log error.

## 6. Finite verification

For any positive integers $A,L$ with $AL=y^q$, $q\ge2$, put $d_p=v_p(A)\bmod q$. Then
$$
  \operatorname{rad}(L)^q \mid L\prod_{p\mid A}p^{d_p},
  \qquad
  \prod_{p\mid A}p^{(q-d_p)\bmod q}\mid L .
$$
Indeed $d_p+v_p(L)$ is divisible by $q$ and if positive is at least $q$. These are [Lean theorems](../spectral/ResidueRadical.lean) `residue_radical` and `residue_forced`. Taking $A=m!$ gives the two finite inequalities behind Section 4.

Run `python -B -S -O experiments/residue_radical_controls.py` for 3,360 exact powers, 760 finite rational identities for the residue sums, and 488,281 signed block decompositions with indices through 9, up to overall sign. The last test checks the radical cover after dividing by the full gcd, the product bound with the factorial gaps restored, and the binomial support bound. These tests cover finite arithmetic only. The asymptotic and geometric arguments remain on paper.
