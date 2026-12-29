# All complementary gaps for sparse factorial sums

**Paper proof for review.** We remove the rational independence condition in the [multiple gap argument](MULTIPLE_GAPS.md) when the number of terms is $o(\log N/\log\log N)$. The key is avoidance of **any fixed homogeneous polynomial** in a tuple of factorial blocks, proved below using prime orders alone. The radical bound uses the [external sharp higher abc input](MULTIPLE_GAPS.md#2-the-higher-abc-input). It does not use the geometric argument with resolved tori.

## 1. Result

Consider signed sums $F$ of distinct positive-index factorials, with maximum $N\to\infty$, minimum $m$, width $W=N-m$ and $r$ terms. Suppose
$$
             r=o(\log N/\log\log N),\qquad W\gg N/\log N.
$$
Set $L=|F|/m!$, $H_*=\log(N!/m!)$. If the positions $(i-m)/W$ converge as sets in Hausdorff distance to a closed set $E\subseteq[0,1]$, then
$$
                 \liminf\frac{\log\operatorname{rad}(L)}{H_*}
                          \ge 1-|E|,                                   \tag{1}
$$
where $|E|$ denotes Lebesgue measure. This includes infinite sets and gaps at dependent rational positions.

If $|F|$ is powerful throughout and $r=o(\log N/\log\log N)$, we in fact have $m=N^{o(1)}$ by Section 5. In particular $W\sim N$, so the width hypothesis is automatic and one can equivalently take the limit of $i/N$. Every such limit must satisfy
$$
             |E|\ge\tfrac12,\qquad
             |E|\ge 1-1/q\quad\text{if all }|F|\text{ are }q\text{-th powers}.
$$
The statement applies to every convergent subsequence. It excludes all measure-zero limits, including infinite countable sets and compact null sets with dense rational dependencies. It leaves positive-measure limiting sets open. Having $o(\log N/\log\log N)$ points in each finite set is consistent with Hausdorff convergence to the whole interval.

## 2. Avoidance for fixed polynomials

Let there be a fixed number $s+1\ge2$ of nonempty factorial blocks with signed sums $B_0,\ldots,B_s$ and minima $a_0<\cdots<a_s\le N$. All indices are at most $N$. The widths of the blocks are unrestricted. Fix $0<\rho\le1$ and assume
$$
                    a_{i+1}-a_i\ge N^{\rho-o(1)} .
$$
Let $P$ be a nonzero homogeneous polynomial with rational coefficients in these $s+1$ variables, with $M\ge2$ distinct nonzero monomials after collection. Put $D=\binom M2$. For any fixed $\eta>0$ assume
$$
                 r\le (1-\eta)\frac{\rho}{D}
                                  \frac{\log N}{\log\log N},             \tag{2}
$$
where $r$ counts all terms in the blocks. We claim $P(B_0,\ldots,B_s)\ne0$ eventually. In fact at a single prime tending to infinity all its monomials have **pairwise distinct** orders. For $M=1$ nonvanishing follows from factorial dominance alone.

For **nonvanishing alone**, [the unique minimum argument](UNIQUE_MINIMUM.md) replaces $D=\binom M2$ by $M-1$ here and in (4) below.

### Choosing the row directions

We argue by extraction as in [the reciprocal prime proof, Sections 2–4](RECIPROCAL_PRIME_GRID.md#2-a-prime-exponential-sum). Use the same $\alpha(u)$ for the vector of block minima. Include 1 explicitly among the transition values, even if $a_s$ is smaller than $N^{1-o(1)}$. Choose $\theta$ in $[b,\rho/D-b]$ with $b,\tau>0$ so small that
$$
               \rho/D-2b>(1+\tau)(1-\eta)\rho/D .
$$
By (2) the measure estimate there leaves a positive-measure set before removal of the fixed transition neighborhoods. Pass to a limit $\theta_*$ off the transitions. Write $X=N^\theta$, $d=\lfloor1/\theta_*\rfloor$, so $d\ge D$ and $D\theta_*<\rho$. For $h\le d$ put
$$
              L_h=\{u\in\mathbb Z^{s+1}:\alpha(u)<h\theta_*\}.
$$
For any fixed $u$, the comparisons of $|u\cdot a|$ with $X^h$ have a power margin. The prime distribution result there applies unchanged. The role of the maximum index is to give $N=o(X^{d+1})$ and the size bounds on coefficients and prefixes. All these hold here.

There is a real vector $\lambda$ with
$$
              0\le\lambda_0<\lambda_1<\cdots<\lambda_s=1,\qquad
                       u\cdot\lambda=0\quad(u\in L_D).
$$
Indeed the orthogonal projection of $a$ to the annihilator of $L_D$ changes it by $o(X^D)$, by using a fixed finite basis of the real span of $L_D$. This preserves the strict ordering by the separation hypothesis. If the first coordinate functional belongs to $L_D$ the projected first coordinate is zero. Otherwise $a_0/X^D\to\infty$ and it is positive. Take one such projected vector sufficiently far along the sequence and divide by its last coordinate. This fixes $\lambda$ once and for all. It need not be the limit of $a/N$.

For each $1\le i\le s$ choose $t_i>0$ with $1<t_i\lambda_i<2$, $t_i\lambda_{i-1}<1$, avoiding integral values at every positive coordinate. Write
$$
                 c^{(i)}_j=\lfloor t_i\lambda_j\rfloor .
$$
Then $c^{(i)}_j=0$ for $j<i$ and $c^{(i)}_i=1$. These vectors span all vectors with coordinate zero at $j=0$. Each is available as a correction in **any** of the first $D$ rows since $L_h\subseteq L_D$ there.

### Separating the orders

Clear denominators in $P$. For each pair of distinct monomials let $u$ be their exponent difference with one fixed orientation. Thus $u\ne0$ and $\sum u_j=0$. Keep the pairs with $u\in L_1$. Each retained $u$ has some $u\cdot c^{(i)}\ne0$ by triangularity and homogeneity. Group it by the **last** such $i$.

Choose nonnegative copy counts $n_1,\ldots,n_s$ in that order. When choosing $n_i$, every pair in group $i$ forbids at most one value, since
$$
                 \sum_{j<i} n_j(u\cdot c^{(j)})+n_i(u\cdot c^{(i)})
$$
has nonzero slope in $n_i$. Later choices do not affect it. Choose between 0 and the size of group $i$ inclusive. This gives
$$
         \sum_i n_i\le D,\qquad u\cdot c\ne0
             \quad\text{for every retained pair},\qquad
                       c=\sum_i n_i c^{(i)}.                            \tag{3}
$$

Use the indicated rows among the first $D$. For each unused row, **including those after $D$**, target zero from the positive side in every nontrivial coordinate. Here is why this simultaneous choice is valid. In row $h$ the projection of $a$ to the annihilator of $L_h$ changes it by $o(X^h)$. A coordinate is then zero if its coordinate functional is in $L_h$, and strictly positive otherwise, by the same power margin. A small positive scalar multiple of one fixed such projection gives arbitrarily small positive coordinates on all nontrivial projections. At a trivial coordinate $a_j/p^h=o(1)$ already and is positive. The same displacement resolves a zero coordinate of a used target $t_i\lambda$ when the projection is nontrivial.

Choose the open sets small enough for all the finitely many forms. The prime estimate supplies primes $p\in(X,2X]$ outside the exceptional prefix divisors, with
$$
      v_j=v_p(B_j)=\sum_{h=1}^d\lfloor a_j/p^h\rfloor .
$$
For each retained pair $u$, the integral vector of row floors minus its prescribed correction pairs to zero with $u$. Indeed $u\cdot a/p^h=o(1)$, the target vectors annihilate $u$, and the open-set errors can be made less than $1/2$ after pairing. Thus $u\cdot v=u\cdot c\ne0$. For every other pair
$$
                 u\cdot v=(u\cdot a)\sum_{h=1}^d p^{-h}+O_{u,d}(1)
$$
has absolute value tending to infinity. Eventually $p$ divides no nonzero coefficient of the fixed integral polynomial. The unique monomial of least order prevents cancellation, proving the claim. This argument only needs separation of the block **minima**. There is no requirement that the log sizes of monomials be well separated.

### Varying coefficients

There is also a quantitative consequence for the coefficients, independent of higher abc. Keep the monomial support fixed. Suppose
$
               \kappa=\limsup\frac{r\log\log N}{\log N}<\rho/D .
$
If a polynomial on this support with nonzero integral coefficients $b_j=b_j(N)$ vanishes at the blocks, then for every $0<\beta<\rho/D-\kappa$ we eventually have
$
                       \log\operatorname{rad}\left(\prod_j|b_j|\right)
                                  > N^\beta .                            \tag{4}
$
Indeed choose a fixed $\beta'>\beta$ so that $\rho/D-\beta'>(1+\tau)\kappa$ with $\tau>0$ small. Restrict the scale choice to $[\beta',\rho/D-b]$ for sufficiently small fixed $b$. There is still positive measure left. The open sets give primes of log weight $\gg X\ge N^{\beta'}$ up to a fixed constant, after removal of the exceptional prefix divisors. Every one of these primes must divide some coefficient, by the same separation. This contradicts any infinite sequence violating (4). This is a restriction on the joint prime support, even when the individual coefficient sizes are unrestricted.

## 3. Application to the exceptional polynomial

Select any fixed finite list of disjoint complementary intervals of $E$. Use the cuts at their midpoints as in [the multiple gap proof, Section 3](MULTIPLE_GAPS.md#3-cutting-at-the-chosen-gaps). Each pair of successive block minima is separated by at least the intervening gap up to an $o(W)$ error. Thus the separation condition holds with $\rho=1$.

For each fixed $\epsilon>0$, take the one homogeneous exceptional polynomial from the rational specialization of [sharp higher abc](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L9-L25). Its number of terms is fixed before taking the limit. Hence the little-oh term hypothesis gives (2) for that polynomial eventually. The primitive gcd accounting in the linked proof now gives
$$
      \liminf\frac{\log\operatorname{rad}(L)}{H_*}
             \ge \sum_{\text{selected gaps}}(\text{length})-\epsilon .
$$
Let $\epsilon$ decrease to zero and then take the supremum over all finite selections. The complement of the closed set $E$ is a countable disjoint union of open intervals, proving (1). No estimate uniform in the number of variables or the degree of the higher abc exception is being used.

## 4. A version permitting arbitrary term counts

The argument in Section 2 also works if for a positive-measure set of $\theta$ in $[b,\rho/D-b]$ each block begins with a nonempty prefix of width at most $N^\theta/(\log N)^{1+\tau}$ followed by no more terms or a gap exceeding $3N^\theta$. The measure must be bounded below independently of $N$ for the fixed polynomial. This is precisely the prefix input to the prime estimate.

Consequently (1) holds without the term bound if for each finite selection of gaps the resulting blocks satisfy this replacement for every fixed $D$, with $\rho=1$. For example it suffices if each such block starts with a term isolated from the next by at least $N^\beta$ for some fixed $\beta>0$ depending on the selection. Only the initial segments are tested. This version does not imply the conclusion about $m$ below.

## 5. Why the minimum is subpolynomial for sparse powerful sums

For completeness, here is a short version of the [Brindza–Erdős prefix argument](UNIFORM_CARDINALITY.md#1-two-restrictions-on-the-first-bits). For every integer $m^{2/3}\le T\le m^{3/4}$ consider primes in $(m/2,(m+T)/2]$. For large $m$ their log weight is $(1+o(1))T/2$ uniformly by [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3). Each has order one in $m!$. If no index has offset from $m$ in $[T/(10\log m),T)$, divide the signed prefix below $m+T$ by $m!$. Its absolute value is nonzero and its log is at most
$$
                 \log 2+\frac{T}{10\log m}\log(m+T)<T/4 .
$$
Some prime in the indicated interval misses the normalized prefix, while all later factorials have order at least two at this prime. This contradicts powerfulness. Taking successive integer cutoffs starting at $\lceil m^{2/3}\rceil$ and growing by a factor $\lceil 20\log m\rceil$ gives $\gg\log m/\log\log m$ disjoint required bands. If $m\ge N^\delta$ along any subsequence with fixed $\delta>0$ this contradicts the term hypothesis, as claimed.

Finally primes through $N$ cost $O(N)=o(H_*)$ when $m=N^{o(1)}$. Above $N$, each prime in $L$ has order at least two for powerful $|F|$ and at least $q$ for a $q$-th power. Their log weight is therefore at most $\log L/2$ or $\log L/q$, respectively. Combine with (1) and $\log L\sim H_*$ to get the stated measure restrictions.

## 6. Verification scope

[RowAvoidance.lean](../spectral/RowAvoidance.lean) proves the integer choice in (3) for each group of affine conditions, the unique-lowest-order noncancellation step for signed integer sums, and the strict determinant inequality in the [previous hull construction](LEGENDRE_HULL.md#4-clearing-every-lower-edge).

Run `python -B -S -O experiments/row_avoidance_controls.py` for 900 tuples of factorials in arithmetic progression. The program selects the rows and realizes their targets by choosing base-10007 digits of a common step. It checks 31,453 pairs of monomials by Legendre's formula, including 1,935 pairs of equal main weight, and 1,008 signed sums with a unique lowest order. These constructions test finite arithmetic. They do not check the prime distribution for prescribed arbitrary indices, the external higher abc theorem, or the asymptotic deductions.
