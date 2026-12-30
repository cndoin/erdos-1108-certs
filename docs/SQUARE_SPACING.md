# Spacing square and fourth-power completions at the same largest index

A [subsequent argument](UNIQUE_TOP_SQUARE.md) improves the pointwise bound to one by considering a product of roots. The sign comparison below gives a separate approach.

**Theorem (paper proof for review).** Fix an integer $c>0$. For every sufficiently large $N$,
$$
 \begin{aligned}
 \#\{1\le a<N:c+a!+N!\ \text{is a square}\}&\le 5,\\
 \#\{1\le a<N:c+a!+N!\ \text{is a fourth power}\}&\le 2.
 \end{aligned}
$$
The threshold can depend on $c$. In particular the first estimate applies to triples starting at 1. It also bounds the number of perfect-power values per sufficiently large $N$ in this family, by [the two-tail theorem](BIVARIATE_TAILS.md). This is a pointwise estimate with the **largest** index fixed.

More precisely, if $k=2$ or $4$ and
$$
                 Y^k=c+a!+N!,\qquad Z^k=c+b!+N!,
                 \qquad 1\le a<b<N,
$$
then as $N\to\infty$ along such pairs, with positive roots,
$$
      \boxed{\quad k(N-b)\le N-a+o(N).\quad}                    \tag{1}
$$
We will also show that the primes $p\le a$ at which the roots are equal modulo $p$ carry asymptotic weight $1/k$ under the weights $(\log p)/(p\log a)$.

## 1. The range of a moving index

Write $j$ for either moving index. The [powerful shift estimate](../spectral/Results.lean) applied at $N$ with shift $c+j!$ gives
$$
         (0.046\log N-1.845)N<\log(c+j!)\le j\log N+\log(c+1).
$$
Thus $j\ge0.04N$ eventually. Also write $c+j!+N!=c+j!Q$ with $Q=1+N!/j!$. Then $\log Q\le (N-j)\log N+\log2$. The [arbitrary shift inequality](../spectral/Results.lean) with exceptional product 1 yields
$$
      0.092 j \le 2.5(N-j)+o(N),\qquad
      \liminf\frac{N-j}{N}\ge\frac{92}{2592}>\frac1{32}.        \tag{2}
$$
For fourth powers we use [the root-sensitive inequality](../spectral/RootCut.lean) with $\log Y\le(N\log N+O(1))/4$ for the corresponding root. It gives
$$
 0.392 j\le 2.035(N-j)+0.93N/4+o(N),\qquad
 \liminf\frac{N-j}{N}\ge\frac{319}{4854}>\frac1{16}.            \tag{3}
$$
The replacement of $\log j$ with $\log N+O(1)$ is valid by the first bound. Since $a\to\infty$, the fixed shift is necessarily $c=u^k$ for a positive integer $u$ by persistence of prime orders.

## 2. Two radicals with a common top term

Pass to any subsequence with limiting ratios for $a,b,N$ relative to $a$. Apply [Section 1 of the comparable-tail proof](COMPARABLE_TAILS.md#1-a-graded-algebra-on-a-subsequence) to the inputs $a!,b!,N!$. In the resulting graded domain $A$ over $\mathbb Q$, denote the three coordinate classes by $X_1,X_2,X_3$ and set
$$
           D_1=c+X_1+X_3,\qquad D_2=c+X_2+X_3.
$$
**Claim.** $D_1 D_2$ is not a square in the fraction field $K$ of $A$.

If it were, there would be nonzero $P,Q\in A$ with $P^2=D_1D_2Q^2$. Choose polynomial representatives. Give the variables positive integer weights $m_1,m_2,n$ preserving the original weight equalities among the finitely many monomials of the resulting relation, with $n>\max(m_1,m_2)$. This is possible since the equalities are rational homogeneous linear equations, and the original real weights satisfy the strict inequalities by (2). Approximate in a rational basis of their solution space and clear denominators.

On substituting $X_1=a!t^{m_1}, X_2=b!t^{m_2}, X_3=N!t^n$, the relation holds identically in $t$ for all sufficiently late members of the sequence. Indeed every original homogeneous component is eventually zero at the factorial inputs. The denominator polynomial is nonzero since $Q$ is eventually nonzero at $t=1$. It follows that the product
$$
              (c+a!t^{m_1}+N!t^n)(c+b!t^{m_2}+N!t^n)
$$
is a square in $\mathbb Q(t)$.

In fact each trinomial $f=c+j!t^m+N!t^n$ is squarefree for large $N$. If $\xi$ were a repeated root, eliminating terms between $f(\xi)=0$ and $\xi f'(\xi)=0$ gives
$$
        (n-m)j!\xi^m=-nc,\qquad (n-m)N!\xi^n=mc.
$$
Take a prime $j<p\le N$, available by (2) and the prime number theorem, larger than the fixed $n,c$. Raising the first identity to $n$ and the second to $m$ would equate $(\xi^m)^n$ and $(\xi^n)^m$ expressed as rational numbers of different $p$-adic orders. This is impossible. Two squarefree polynomials with square product in $\mathbb Q(t)$ have the same irreducible factors. These two have equal constant terms and are distinct, a contradiction. This proves the claim even when $b/a\to1$.

## 3. Agreement of the roots at primes

Consider the integer $W=Y^{k-1}Z$ and $D=D_1^{k-1}D_2$, so that $W^k=D$ on evaluation. The preceding claim implies that $D$ is not a square in $K$. Hence $T^k-D$ is irreducible for $k=2,4$. For $k=4$ the only additional possibility from two quadratic factors would make $D$ a negative square, impossible by positive rational evaluations as in [the root extension argument](COMPARABLE_TAILS.md#2-the-root-extension-and-the-number-of-monomials).

We use the [prescribed-root weight bound](COMPARABLE_TAILS.md#3-a-bound-on-the-weight-of-a-prescribed-root) for this polynomial $D$. To detail the extension, its constant term is $c^k$ and the remaining terms have positive weights. For a sign $\sigma=\pm1$ use the formal root
$$
                \sigma c\left(1+(D-c^k)/c^k\right)^{1/k}.
$$
The support of a product cannot decrease in weight on substitution. Truncation to a fixed total degree suffices as before. In place of the previous weight allowance for the root, use any constant $R_*$ strictly greater than the limiting ratio $\log W/\log(a!)$, finite by (2) and the lower bound for $a/N$. Thus the $k$ coefficient polynomials in the argument have weights in $[t,B-R_*)$. This fixed change leaves the leading dimension inequality unchanged. Irreducibility just proved gives the same resultant nonvanishing. For $p\le a$ outside a fixed finite set, if $W\equiv\sigma c\bmod p$, the truncated root lifts to the required precision since $k(\sigma c)^{k-1}$ is a unit. The rest of the divisibility argument uses only the factorial weights, exactly as before. This gives, for each sign,
$$
      \limsup\sum_{\substack{p\le a\\W\equiv\sigma c\bmod p}}
                  \frac{\log p}{p\log a}\le\frac1k .
$$

At primes outside divisors of $2c$, the two signs here are equivalent to $Z\equiv\pm Y\bmod p$. For $k=2$ they cover all such primes. For $k=4$ they cover at least those $p\equiv3\bmod4$, of limiting weight $1/2$, because $Z/Y$ is a fourth root of unity. Thus the weight of **each** sign tends to $1/k$ in either case. Every subsequence with a putative deviation allows the same extractions, so the assertion holds along the original sequence.

## 4. Spacing and count

For $p\le a$ outside divisors of $2c$, when $Z\equiv Y\bmod p$ the quotient $(Z^k-Y^k)/(Z-Y)$ is a unit modulo $p$. As $a!\mid b!-a!=Z^k-Y^k$, we get $v_p(Z-Y)\ge v_p(a!)$ on this set. Legendre's formula and the agreement weight give
$$
          \log(Z-Y)\ge (1/k+o(1))a\log N .
$$
Indeed replacing $v_p(a!)$ with $a/p$ costs $O(a)$ in total log weight. On the other hand $Y\ge(N!)^{1/k}$ and
$$
              0< Z-Y\le b!/(N!)^{(k-1)/k}.
$$
Taking logs and applying Stirling gives (1).

If six indices $a_1<\cdots<a_6$ were possible for squares along an unbounded sequence of $N$, iterate (1) on the five successive pairs. This gives $N-a_6\le N/32+o(N)$, contrary to (2). Three indices for fourth powers would similarly give $N-a_3\le N/16+o(N)$, contrary to (3).

The conclusion concerns multiplicity at one largest index. It still allows isolated square values with arbitrarily large largest index.
