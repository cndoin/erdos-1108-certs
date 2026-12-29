# Uniqueness of a square completion at a fixed largest index

**Theorem (paper proof for review).** For every finite set $C$ of positive integer shifts, for all sufficiently large $N$, there is **at most one pair**
$$
                  (c,a)\in C\times\{1,\ldots,N-1\}
                  \quad\text{with}\quad c+a!+N!\ \text{a square}.
$$
By the [two-moving-factorial result](BIVARIATE_TAILS.md), the same assertion holds for perfect powers of any exponent at least two in union. In particular for large $N$ there is at most one middle index in a perfect-power triple $1+a!+N!$. This improves the earlier [spacing bounds](SQUARE_SPACING.md) without needing a distribution theorem for signs.

The main step does not require that either value be a square. For fixed $\eta>0$, take two distinct pairs $(c,a),(d,b)$ with $c,d\in C$ and
$$
                   \eta N\le a,b\le (1-\eta)N .
$$
For all sufficiently large $N$ we prove that **the product**
$$
                         (N!+a!+c)(N!+b!+d)                   \tag{1}
$$
is not a square. Equivalently the two values cannot even belong to the same square class. They are allowed to have equal middle indices when the shifts differ.

## 1. A common large divisor for monomials

Suppose (1) is a square along an unbounded sequence. Fix the two shifts on a subsequence and take limits $a/N\to\alpha$, $b/N\to\beta$, both in $[\eta,1-\eta]$. Write
$$
              X=a!,\quad Y=b!,\quad Z=N!,\qquad H=\log Z.
$$
The weight of a monomial $X^iY^jZ^h$ is $\alpha i+\beta j+h$. Its log size divided by $H$ tends to this weight. There is also a common divisibility bound for any fixed finite list of such monomials. Put
$$
          m_p=\min\{v_p(X)/\alpha,\ v_p(Y)/\beta,\ v_p(Z)\},
                   \qquad p\le\min(a,b).
$$
Then $\sum m_p\log p=(1+o(1))H$. In fact Legendre's formula gives $m_p=(1+o(1))N/p+O_\eta(N/p^2+1)$ with uniform main coefficient. The summed error is $O_\eta(N)$, using the elementary Chebyshev bound. Also $\sum_{p\le\min(a,b)}(\log p)/p\sim\log N$, for instance by applying the same formula to $\min(a,b)!$.

Thus for any fixed $s\ge0$ all monomials of weight at least $s$ are divisible by the integer
$$
                       G_s=\prod p^{\lfloor s m_p\rfloor},
                     \qquad \log G_s=(s+o(1))H.                \tag{2}
$$
Rounding costs $O(N)$ in the logarithm. As a consequence, any fixed rational polynomial relation in $X,Y,Z$ holding eventually splits into relations at each separate weight. Indeed, after clearing denominators, a nonzero sum of terms at the top weight would by (2) be larger than all lower terms together for large $N$. Remove this weight and repeat.

## 2. Expansion at infinity

Let $W$ be the positive integer square root of (1). Choose an integer $L$ with $(L+1)\eta/2>1$. Since $(X+c)/Z$ and $(Y+d)/Z$ are eventually at most $Z^{-\eta/2}$, the ordinary real expansion gives
$$
 WZ^L=
 \sum_{i+j\le L}\binom{1/2}{i}\binom{1/2}{j}
                 Z^{L+1-i-j}(X+c)^i(Y+d)^j
       +O_L\left(Z^{L+1-(L+1)\eta/2}\right).                   \tag{3}
$$
The remainder follows by absolute convergence of the two binomial series on a fixed smaller disk. All exponents of $Z$ in the displayed polynomial are nonnegative. Expand the shifts, then keep precisely the monomials of weight **at least** $L$ in a polynomial $P(X,Y,Z)$. There are finitely many discarded weights, all strictly below $L$. Thus for some fixed $\epsilon>0$,
$$
                    |W Z^L-P(X,Y,Z)|\ll Z^{L-\epsilon}.
$$
On multiplying by a fixed common denominator this difference is an integer divisible by $G_L$. Indeed every retained term has the required weight and $G_L$ divides $Z^L$. By (2) the difference is exactly zero eventually. In particular
$$
             Z^{2L}(Z+X+c)(Z+Y+d)=P(X,Y,Z)^2                 \tag{4}
$$
holds along the sequence. This step uses the integrality of the product root $W$. A single root with leading term $\sqrt{Z}$ does not give the same integer comparison.

## 3. The polynomial identity is impossible

By Section 1 the relation (4) holds at each weight separately. Choose positive integer weights $m_1,m_2,n$ preserving all the original weight equalities among the finitely many monomials in (4) with $n>m_1,m_2$. Indeed the equalities are rational linear equations satisfied by $(\alpha,\beta,1)$, so rational approximation in a basis of the solution space preserves the strict inequalities, and we can clear denominators.

Substitute $X t^{m_1},Y t^{m_2},Z t^n$ into (4). Its two sides now agree identically as polynomials in $t$ for all sufficiently late members of the sequence. Dividing by $(Z t^n)^{2L}$ shows that
$$
                     (c+Xt^{m_1}+Zt^n)(d+Yt^{m_2}+Zt^n)
$$
is a square in $\mathbb Q(t)$.

Each trinomial $f=e+j!t^m+N!t^n$ here is squarefree. A repeated root $\xi$ would satisfy
$$
                   (n-m)j!\xi^m=-ne,\qquad (n-m)N!\xi^n=me.
$$
A prime $j<p\le N$ larger than $n,e$ exists eventually by the prime number theorem since $j\le(1-\eta)N$. At this prime the first expression for $\xi^m$ is a rational unit, while the second expression for $\xi^n$ has strictly negative order. This contradicts $(\xi^m)^n=(\xi^n)^m$.

A product of two squarefree polynomials can be a square in $\mathbb Q(t)$ only if their irreducible factors coincide. Their leading coefficients are equal. They must therefore be identical, forcing $c=d$ and $X=Y$, hence $a=b$. This contradicts distinctness and proves the square-class assertion.

## 4. Passing to the Erdős families

[Section 1 of the spacing argument](SQUARE_SPACING.md#1-the-range-of-a-moving-index) already bounds any square completion away from both ends. The [Lean shift estimates](../spectral/Results.lean) give $\liminf a/N\ge0.046$ and $\liminf(N-a)/N\ge92/2592$. These estimates apply uniformly over finite $C$, so $\eta=1/40$ suffices eventually. Two square completions would have square product, contradicting Section 3. Fourth powers are squares, and the [bivariate proof](BIVARIATE_TAILS.md) leaves only finitely many tuples over all other exponents combined for each $c$. This proves the theorem.

For triples with minimum at least 2 the largest index is already bounded, by [the small-cardinality argument](SMALL_CARDINALITY_FINITE.md). For four terms with minimum at least 2, [the minimum bound](FOUR_TERM_PRIME_PRODUCT.md) and the valuation-one obstruction put the two smallest indices below 2001, so one may take as $C$ the corresponding finite set of two-term shifts together with 1. Distinct such prefixes give distinct shifts by uniqueness of factorial digits. Thus for sufficiently large $N$ there is at most one perfect-power set with maximum $N$ among **all triples and all four-term sets with minimum at least 2 together**.

This conclusion allows one isolated solution for each of infinitely many different largest indices. The proof is asymptotic and gives no numerical threshold for uniqueness.

The [top-digit theorem](TOP_DIGITS.md) extends the separation to boundedly many lower terms with any shared group of top digits.

## Verification scope

[IntegralTop.lean](../spectral/IntegralTop.lean) checks the exact integer identity once the cleared expansion terms and remainder meet the divisibility and size hypotheses. It also rules out the necessary equality obtained by eliminating a repeated root from the two displayed equations in Section 3, after taking absolute values. The asymptotic estimates, power series, weight specialization and polynomial factorization are paper arguments.

Run `python -B -S -O experiments/integral_top_controls.py` for 144 exact rational expansions, including coincident and distinct pairs and 576 monomials exactly at the cutoff. The checks verify the common divisor on every kept monomial and recover all weights at least $2L+1$ of the squared expansion. They are finite algebraic tests and give no numerical threshold for uniqueness.
