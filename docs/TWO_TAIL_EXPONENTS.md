# Exponents outside the divisors of 24 with two moving factorials

The [two-variable extension](BIVARIATE_TAILS.md) treats the additional exponents 3 and 8, leaving only 2 and 4 in the two-moving-factorial problem.

**Theorem (paper proof for review).** Fix any positive integer $c$. There are only finitely many tuples
$$
 (a,b,y,k),\qquad 1\le a<b,\quad y\ge2,\quad k\ge2,\quad
 c+a!+b!=y^k,\quad k\nmid24.
$$
The union over exponents is included. The argument gives no numerical upper bound on the exceptional tuples.

**Consequences for Erdős #1108.** For sums of at most three distinct positive factorials, or at most four when the minimum is at least 2, all exponents outside
$$
 \{2,3,4,6,8,12,24\}
$$
give only finitely many solutions **in total**. The remaining exponents are not settled by this theorem. The proof does not address general powerful numbers with two moving indices.

## 1. Bounding the index ratio

Suppose $b\to\infty$ in a sequence of solutions. Every perfect power with exponent at least two is powerful. Apply [the Lean theorem powerful_shift](../spectral/Results.lean) to $b!$ with shift $c+a!$. It gives
$$
 (0.046\log b-1.845)b < \log(c+a!) \le a\log b +\log(c+1).
$$
In particular $a\to\infty$ and $b/a<25$ eventually. Pass to a subsequence with $b/a\to R\in[1,25]$. Set $z=a!$, so $\log z\sim a\log a$ and $\log(b!)/\log z\to R$ by Stirling's formula.

It suffices to consider solutions with an exponent $K$ equal to 9, 16, or a prime at least 5. Indeed, one of these divides every $k\nmid24$. Replace $y$ by $y^{k/K}$ and denote the resulting base by $Y$. Bounded $b$ gives only finitely many original tuples, since $2^k\le c+a!+b!$.

## 2. Excluding a fixed exponent

Fix one such $K$. If any prime order in $c$ is not divisible by $K$, this same order persists in $c+a!+b!$ for all sufficiently large $a$, giving a contradiction. Thus $c=u^K$ for a fixed positive integer $u$.

Choose $d\mid K$, put $q=K/d$ and retain the primes $p\nmid Ku$ satisfying $\gcd(K,p-1)\mid d$. Write $\delta$ for the fraction of reduced classes modulo $K$ satisfying this condition.

| $K$ | $d$ | $q$ | Excluded unit classes | $\delta$ |
|---|---:|---:|---|---:|
| prime $\ge5$ | 1 | $K$ | $1\bmod K$ | $(K-2)/(K-1)$ |
| 9 | 3 | 3 | $1\bmod9$ | $5/6$ |
| 16 | 4 | 4 | $1\bmod8$ | $3/4$ |

In each case $\delta-1/q\ge1/2$. For retained $p\le a$, the residue of $Y/u$ has order dividing $\gcd(K,p-1)$. Consequently $W=Y^d/u^d$ is 1 modulo $p$ and
$$
 W^q=1+z/c+b!/c.
$$
Only this particular branch of the root is used. Uniqueness of all $q$-th roots modulo $p$ is unnecessary.

### Interpolation with the actual order supplied by the second factorial

Fix $i\ge0$ and $t=2i+1$. There are integer polynomials $A_i,B_i$ of degree **exactly** $i$ such that
$$
 A_i(X)+B_i(X)(1+X)^{1/q}=O(X^t)
$$
as formal series. Use the [interpolation formula](THIRD_INDEX.md#2-two-explicit-interpolation-forms) on the nodes $0,\ldots,i$ and $1/q,\ldots,i+1/q$, clearing denominators. To see the identity directly, weight each $(1+X)^\lambda$ by $1/\prod_{\mu\ne\lambda}(\lambda-\mu)$ over these nodes. At degree $j<t$ the sum vanishes by interpolation of $\binom{\lambda}{j}$, a polynomial of degree $j$. The leading coefficient of each polynomial comes from its unique highest node and is nonzero.

For each retained $p\le a$ put
$$
 e_p=\min\big(t\,v_p(a!),v_p(b!)\big),\qquad M_i=\prod p^{e_p},
$$
where the product is over those retained primes. The truncation of $(1+X)^{1/q}$ through degree $t-1$ has $p$-integral coefficients. Indeed the numerator factors $1-jq$ in the binomial coefficient of order $s$ include at least $\lfloor s/p^h\rfloor$ multiples of $p^h$ for each $h\ge1$. At $X=z/c$ the truncation has $q$-th power congruent to $1+z/c$ modulo $p^{e_p}$. It is 1 modulo $p$, as is $W$. Their difference of $q$-th powers factors with the other factor congruent to $q\ne0$ modulo $p$. Thus the truncation agrees with $W$ modulo $p^{e_p}$. Interpolation gives the integer divisibility
$$
 M_i\mid H_i=c^i\big(u^d A_i(z/c)+Y^d B_i(z/c)\big).
$$

For fixed $i$ and $K$, $H_i\ne0$ for all sufficiently large $a$. In fact $A_i(z/c)/B_i(z/c)$ tends to a finite constant and $Y^d\to\infty$. This also gives
$$
 \limsup\frac{\log |H_i|}{\log z}\le i+\frac Rq.
$$

By Legendre's formula, for $m=a,b$ and $p\le a$,
$v_p(m!)=m/p+O(m/p^2+1)$. Taking minima preserves the error up to a factor depending on $t$. Summing after multiplication by $\log p$ costs $O_t(a)$ since $b=O(a)$ and $\vartheta(a)=O(a)$. The prime number theorem in fixed arithmetic progressions and partial summation give $\sum_{p\le a,\ \mathrm{retained}}\log p/p=\delta\log a+o(\log a)$. Therefore
$$
 \frac{\log M_i}{\log z}\longrightarrow\delta\min(2i+1,R).
$$
In particular **for every fixed** $i\ge0$,
$$
 \delta\min(2i+1,R)\le i+R/q. \tag{1}
$$
Using the minimum is essential even when $b$ falls slightly short of $(2i+1)a$.

### Choosing the degree

Take the unique $i\ge0$ with $2i<R\le2i+2$. If $R\le2i+1$, the left side of (1) minus the right is at least $R/2-i>0$. If $R>2i+1$, it is at least $1/2-1/q>0$. This contradiction proves finiteness for the fixed $K$.

## 3. Uniformity over primes

It remains to exclude a sequence of primes $K\to\infty$. If $c>1$ a fixed positive prime order of $c$ rules this out. Suppose $c=1$. Eventually $K$ is odd and $Y$ is odd. Factoring $Y^K-1$ shows $v_2(Y-1)\ge v_2(a!)$, so $\log Y\gg a$ and $K=O(\log a)$.

Here is the needed uniform progression argument, specialized from the [varying-exponent estimate](COMPLETE_BOUNDARY_THEOREMS.md). Put $U=\exp((\log a)^{1/4})$. For $U\le x\le a$, $K=O((\log x)^4)$. Use the [Siegel–Walfisz theorem, Theorem 11.5](https://kskedlaya.org/ant/chapter-11.html) for the single class $1\bmod K$, with logarithmic error exponent 8. Prime powers contribute $O(\sqrt x\log^2 x)$ and may be absorbed. Partial summation on $[U,a]$, together with the bound $O(\log U)$ on the part below $U$, gives
$$
 \sum_{\substack{p\le a\\p\equiv1\bmod K}}\frac{\log p}{p}
 \le \frac{\log a}{K-1}+O(\log U)+O(1)=o(\log a).
$$
The excluded prime $K$ costs $O(a)$ in factorial weight. At every other prime $p\le a$ outside this class, $Y\equiv1\bmod p$ and the order of $Y^K-1$ equals that of $Y-1$. Hence $\log(Y-1)\ge(1-o(1))\log z$, contradicting $\log Y/\log z\to0$.

## 4. Returning to sums of factorials

Single terms with index above 1 fail by Bertrand's theorem. Pairs and triples starting at 2 or above are already bounded by the [small-cardinality proof](SMALL_CARDINALITY_FINITE.md). For triples starting at 1 use $c=1$. For four terms with minimum $m\ge2$, the [prime-product proof](FOUR_TERM_PRIME_PRODUCT.md) gives $m\le1000$. A prime $m/2<p\le m$ forces the second index to be less than $2p\le2000$. There are only finitely many choices of their sum $c$, so the theorem applies to the final two indices for each of them.

## Verification scope

[TailContact.lean](../spectral/TailContact.lean) verifies the degree choice in `tail_degree` with $\rho=1/q$. It also checks an algebraic variant of the local step in `tail_contact`. Put $P=-u^dc^i A_i(z/c)$, $B=c^i B_i(z/c)$ and $w=Y^d$. The formal identity implies $z^t\mid P^q-(c+z)B^q$ since the polynomial in $z$ has integer coefficients and its first $t$ coefficients vanish. The constant terms give $P\equiv wB\pmod p$ for retained primes. After discarding the finitely many primes dividing the nonzero constant term of $P$, the lemma gives $p^{e_p}\mid P-wB=-H_i$. Discarding these primes costs $O_{K,i,c}(a)$ in logarithmic weight. The lemma takes the contact identity and branch congruence as hypotheses.

The [arithmetic controls](../experiments/two_tail_exponent_controls.py) check interpolation, leading coefficients, reduced classes, the two linear pieces of the degree selection and modular divisibility in both regimes of the minimum. They test $u=1,2$ and include $q=4$. Run

~~~sh
python -B -S -O experiments/two_tail_exponent_controls.py
~~~

The proof above uses the kernel-checked height bound, a published prime distribution theorem and an asymptotic argument. The arithmetic tests do not formalize this argument. No claim of priority is made.
