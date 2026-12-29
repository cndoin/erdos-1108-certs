# Two moving factorials reduce to squares and fourth powers

**Theorem (paper proof for review).** Fix a positive integer $c$. The equation
$$
        c+a!+b!=y^k,\qquad 1\le a<b,\quad y\ge2,\quad k\ge2
$$
has only finitely many tuples with $k\notin\{2,4\}$. This is simultaneous in the exponent. No effective bound on the exceptional tuples is claimed.

By the [one-variable argument](TWO_TAIL_EXPONENTS.md), we only need to treat $k=3$ and $k=8$. Indeed the remaining divisors of 24 other than 2 and 4 are multiples of 3 or 8. For any such multiple replace $y$ by the appropriate power of $y$. Bounded $b$ permits only finitely many exponents.

The point of adding a **second variable** to the interpolation is to use all primes up to $a$, including the primes at which a prescribed branch of the root is unavailable. At those primes the auxiliary polynomial still vanishes to a lower order.

A [graded algebra argument](COMPARABLE_TAILS.md) handles any fixed number of comparable moving factorials. In the two-factorial setting the spectral estimate below supplies comparability automatically.

## 1. Setup and factorial weights

Fix $k=3$ or $8$ and suppose $b\to\infty$ along solutions. The [spectral bound](../spectral/Results.lean) applied to $b!$ with shift $c+a!$ gives
$$
 (0.046\log b-1.845)b<\log(c+a!)\le a\log b+\log(c+1)
$$
eventually. Pass to a subsequence with $a\to\infty$ and $b/a\to R\in[1,25]$. Since every prime order of $c$ persists for all sufficiently large $a$, we must have $c=u^k$ with $u$ a positive integer.

Write $x=a!$, $z=b!$, $H_0=\log x$, and give $X^i Z^j$ weight $i+Rj$. Then $\log z/H_0\to R$. For $p\le a$ put
$$
 m_p=\min\{v_p(x),v_p(z)/R\}.
$$
For primes in a fixed union of reduced classes of relative size $\delta$, omitting any fixed finite set,
$$
 \sum_{p\le a,\ \text{selected}}m_p\log p=(\delta+o(1))H_0.       \tag{1}
$$
Indeed Legendre's formula gives $v_p(n!)=n/p+O(n/p^2+1)$ for $p\le n$. In the minimum the main term becomes $\min(a,b/R)/p=(1+o(1))a/p$. The errors summed with weight $\log p$ are $O(a)$ since $b=O(a)$ and $\sum_{p\le a}\log p=O(a)$. Use the prime number theorem in fixed progressions and partial summation for $\sum (\log p)/p$ over the selected primes. For example, [Kedlaya, Theorem 11.5](https://kskedlaya.org/ant/chapter-11.html) suffices. Rounding any fixed multiple of $m_p$ down costs $O(a)$ in this sum.

## 2. Nonvanishing on the actual factorials

Every fixed nonzero polynomial $G\in\mathbb Q[X,Z]$ satisfies $G(x,z)\ne0$ eventually on this subsequence. Clear denominators, let $w$ be the largest weight of a monomial with nonzero coefficient and let $G_w$ collect the terms of exactly this weight.

First $G_w(x,z)\ne0$ eventually.

* If $R=1$, write it as $x^w$ times a nonzero polynomial in $z/x$. This ratio is at least $a+1$.
* If $R>1$, take a prime $a<p\le b$, available eventually by the prime number theorem. After dividing out the smallest power of $z$ occurring in $G_w$, exactly one term survives modulo $p$. Indeed, the smallest exponent $j$ fixes $i$ on the line $i+Rj=w$, the coefficient is fixed, and $p\nmid x$.

Now every term of $G_w(x,z)$ is divisible by
$$
                  \prod_{p\le a}p^{\lfloor w m_p\rfloor}.
$$
By (1) the log of this product is $(w+o(1))H_0$. The terms of strictly smaller weight together have absolute value at most $\exp((w-\eta)H_0)$ for some fixed $\eta>0$ eventually, if present. They cannot cancel the nonzero leading sum. This argument also handles rational limiting ratios with many tied monomials.

## 3. A polynomial with two orders of contact

Use the following parameters. A good prime is taken outside a fixed exceptional set including primes dividing $ku$.

| $k$ | $d$ | $q=k/d$ | good classes | $\delta$ | $H$ |
|---:|---:|---:|---|---:|---:|
| 3 | 1 | 3 | $p\equiv2\bmod3$ | $1/2$ | 4350 |
| 8 | 4 | 2 | $p\not\equiv1\bmod8$ | $3/4$ | 5000 |

Set $t=3000$, $Y=y^d$ and $D(X,Z)=c+X+Z$. We have $Y^q=D(x,z)$. At every good prime up to $a$, $Y\equiv u^d\bmod p$ since the order of $y/u$ divides $\gcd(k,p-1)$, which divides $d$.

Take a rational polynomial
$$
 P(X,Z,T)=\sum_{h=0}^{q-1} P_h(X,Z)T^h
$$
with each $P_h$ supported on $t\le i+Rj<H-R$. Require all coefficients of weight below $2t$ to vanish in the formal series
$$
             P\left(X,Z,u^d(1+(X+Z)/c)^{1/q}\right).             \tag{2}
$$
Those below $t$ already vanish. Write $A(s)=\#\{(i,j)\in\mathbb Z_{\ge0}^2:i+Rj<s\}$. The unit squares based at these lattice points cover the open triangle and are contained up to their boundary in the triangle of cutoff $s+1+R$. Thus
$$
 \frac{s^2}{2R}\le A(s)\le\frac{(s+1+R)^2}{2R}.
$$
The number of unknowns $q(A(H-R)-A(t))$ exceeds the number of equations $A(2t)-A(t)$ because in both rows
$$
 q(H-25)^2>(q-1)(t+26)^2+(2t+26)^2.
$$
Choose a nonzero solution and clear its denominators. All parameters and coefficients are now fixed along the subsequence.

## 4. Size and local divisibility

Put $B=P(x,z,Y)\in\mathbb Z$. This integer is eventually nonzero. In fact $T^q-D$ is irreducible over $\mathbb Q(X,Z)$ by Eisenstein at the prime polynomial $D$. As $\deg_T P<q$, their resultant in $T$ is a nonzero polynomial in $X,Z$. If $B=0$, this resultant vanishes at $(x,z)$, contrary to Section 2.

Since $\log Y/H_0\to R/q$, every monomial in the evaluation has limiting log size divided by $H_0$ strictly less than $H-R+(q-1)R/q<H$. Consequently
$$
                \limsup\frac{\log|B|}{H_0}\le H.
$$

At each prime $p\le a$ the support restriction gives $v_p(B)\ge\lfloor t m_p\rfloor$. At good primes we claim $v_p(B)\ge\lfloor 2t m_p\rfloor$. To verify this, omit the finitely many small primes $p\le 2t$. Truncate $u^d(1+(X+Z)/c)^{1/q}$ in total degrees $<2t$, obtaining $S(X,Z)$ with $p$-integral coefficients. Its $q$-th power agrees with $D$ in total degrees below $2t$. All remaining terms have weight at least $2t$, hence
$$
               S(x,z)^q\equiv Y^q\pmod{p^{\lfloor2t m_p\rfloor}}.
$$
The other factor after taking out $S(x,z)-Y$ is a unit modulo $p$, as it reduces to $q(u^d)^{q-1}$. This proves the same congruence between $S(x,z)$ and $Y$. By (2), $P(X,Z,S(X,Z))$ has no terms of weight below $2t$ because truncating the series changes only terms of total degree at least $2t$. Evaluation proves the claim.

Apply (1) once to all primes and once to the good primes. This gives
$$
             \liminf\frac{\log|B|}{H_0}\ge t(1+\delta).
$$
The two lower bounds are 4500 and 5250, strictly larger than 4350 and 5000 respectively. This contradiction completes the proof.

## Consequence for Erdős #1108

Combining with [the minimum bounds](FOUR_TERM_PRIME_PRODUCT.md) and [the small-cardinality reduction](SMALL_CARDINALITY_FINITE.md), only finitely many tuples with $k\notin\{2,4\}$ arise from sums of at most three distinct positive factorials, or at most four with minimum at least 2. For the latter case with four terms, the first two indices are bounded and their factorials supply the fixed positive $c$. For a triple starting at 1 use $c=1$. Here bases are at least 2, so the value 1 contributes no tuples. Since fourth powers are squares, the only remaining finiteness problem for perfect-power **values** in these families is the square case. General powerful numbers are still outside this conclusion.

## Verification scope

[BivariateTail.lean](../spectral/BivariateTail.lean) checks three implications. The dimension and strict size margins follow from the area estimates after multiplying the lattice counts by $2R$. The support condition transfers the two factorial orders to the order of any integral polynomial with the indicated monomials. The lifting lemma works with $S/B$ for an integer numerator and a denominator prime to $p$, and checks the transfer to $Y$ after clearing the denominator to power $q$. These lemmas do not formalize the whole theorem. The prime estimates, polynomial construction, eventual nonvanishing and asymptotic comparison remain on paper.

Run `python -B -S -O experiments/bivariate_tail_controls.py` for 14 exact lattice budgets at the stated parameters and 32 small examples of the linear system using exact rational elimination. For these examples we normalize $X,Z$ by $c$ and $T$ by $u^d$. Both local orders are checked with independent lifts of modular roots at $u=1,2$, with 256 distinguished and 320 other roots. The small systems test contact only and use a wider support than the dimension proof.
