# The top digits determine a sparse sum within its square class

**Theorem (paper proof for review).** Fix an integer $s\ge1$ and $0<\eta<1$. For all sufficiently large $N$, let $S,T\subseteq\{1,\ldots,N\}$ have at most $s$ elements each and contain $N$. Suppose
$$
 S\cap((1-\eta)N,N]=T\cap((1-\eta)N,N].
$$
If the product $F(S)F(T)$ is a square, where $F(S)=\sum_{i\in S}i!$, then $S=T$.

The square class can vary arbitrarily with $N$. Requiring the product to be a square is equivalent to requiring a common squarefree part. No assumptions on the minimum indices are used.

In particular there is at most one square sum, simultaneously among all sets of size at most $s$, with largest index $N$ and all lower indices at most $(1-\eta)N$. More generally even a shared cluster of large indices is allowed. This extends [uniqueness for two moving factorials](UNIQUE_TOP_SQUARE.md).

See [the quantitative version](QUANTITATIVE_TOP.md) for a shrinking interval and a growing term bound in the case of a fixed gap.

## 1. A signed factorial sum misses a prime

Fix $r\ge1$ and $0<\delta<1$. For large $n$, a signed sum
$$
                B=\sum_{i=1}^r \sigma_i m_i!,\qquad
 1\le m_1<\cdots<m_r\le(1-\delta)n,\quad \sigma_i\in\{-1,1\}
$$
is not divisible by every prime up to $n$.

Indeed suppose otherwise and put $m_{r+1}=n$, $D_j=m_j-m_1$. Each prime $m_1<p\le m_{j+1}$ divides
$$
                  B_j=\sum_{i=1}^j \sigma_i m_i!/m_1!
$$
because it divides the entire omitted suffix and is coprime to $m_1!$. The sum $B_j$ is nonzero since the largest factorial exceeds the sum of all smaller positive factorials. Also $|B_j|\le r n^{D_j}$. With $\vartheta(u)=\sum_{p\le u}\log p$ this gives
$$
            \vartheta(m_{j+1})-\vartheta(m_1)\le\log r+D_j\log n .
$$
For fixed $A=r+2$ the prime number theorem with logarithmic error gives $\vartheta(u)=u+O_r(n/(\log n)^A)$ uniformly for $0\le u\le n$. Apply [Theorem 11.5 at modulus 1](https://kskedlaya.org/ant/chapter-11.html) for $u\ge\sqrt n$, removing prime powers, and use the elementary bound below $\sqrt n$. It follows that
$$
              D_{j+1}\le D_j\log n+O_r(n/(\log n)^{r+2}).
$$
Iterating from $D_1=0$ gives $D_{r+1}=O_r(n/(\log n)^3)$, contrary to $n-m_1\ge\delta n$. This is the prefix prime-product argument with signs allowed.

## 2. Grouping indices of equal limiting size

Suppose distinct sets give counterexamples along $N\to\infty$. Pass to a subsequence on which the ordered union has fixed length, the two membership patterns are fixed and all ratios $i/N$ in the union converge. Give each factorial variable the weight $\lambda_i=\lim i/N$, possibly zero, and put $H=\log(N!)$.

All indices of weight 1 are common. Write $A$ for the sum of their factorials and $n$ for their smallest index. Then $n/N\to1$, $n!\mid A$ and $\log A=(1+o(1))H$. Write $F(S)=A+U$ and $F(T)=A+V$. There is a fixed $\rho>0$ such that $U/A,V/A\le\exp(-\rho H)$ eventually, since the remaining weights form a finite list strictly below 1. Zero remainders are allowed.

The weight of a monomial is the sum of its variable weights with multiplicities. Its log size is $(\lambda+o(1))H$ at weight $\lambda$. For any fixed $w\ge0$ every monomial with weight at least $w$ has a **common** integer divisor $G_w$ with
$$
                         \log G_w=(w+o(1))H.
$$
To see this, take primes up to the least index of positive weight and use
$$
        G_w=\prod_p p^{\left\lfloor w\min_{i:\lambda_i>0}
                       v_p(i!)/\lambda_i\right\rfloor}.
$$
Here $i$ ranges over the fixed positions in the union. The [Legendre estimate](UNIQUE_TOP_SQUARE.md#1-a-common-large-divisor-for-monomials) applies since every positive weight is fixed and there are finitely many. Zero-weight factors require no contribution.

It follows that a fixed rational polynomial identity in the factorial variables holding along the sequence splits into identities at each weight separately for all sufficiently late members. After clearing denominators, a nonzero sum at the largest weight would be an integer divisible by $G_w$, which is too large for the strictly lower weights to cancel. Iterate over the finite set of weights.

## 3. Extracting the first differing coefficient

Let $W$ be the positive integer square root of $(A+U)(A+V)$. Fix $L$ so that $(L+1)\rho>2$. Expand
$$
 W A^L=\sum_{i+j\le L}\binom{1/2}{i}\binom{1/2}{j}
             A^{L+1-i-j}U^iV^j+O_L\left(A^{L+1} e^{-(L+1)\rho H}\right).
$$
This is the two-variable Taylor expansion at zero in $U/A,V/A$. Expand all sums and retain the terms of weight at least $L$ as a rational polynomial $P$. Every other term has a strictly smaller weight. Together with the Taylor error they are bounded by $\exp((L-\epsilon)H)$ for some fixed $\epsilon>0$ eventually. On clearing a fixed denominator, $W A^L-P$ becomes an integer divisible by $G_L$ because every term of $A^L$ has weight $L$. Hence the difference vanishes eventually. We get the fixed identity
$$
                         P^2=A^{2L}(A+U)(A+V).                 \tag{1}
$$

Rescale each factorial variable by $t^{d_i}$, choosing integer degrees $d_i$ that preserve weight equalities and strict order among the finitely many monomials in (1), in $P$, in $A^L$ and among the variables. Include the constant monomial. This is possible by rational approximation inside the solution space of the homogeneous equalities followed by clearing denominators. In particular zero weights get degree zero, and all top indices get a common positive degree $D$. Section 2 implies that the rescaled identity holds in $\mathbb Q[t]$. Since the rescaled $A$ equals $At^D$, and every term of $P$ has degree at least $LD$, the rescaled product of the two sums is a square in $\mathbb Q[t]$. Reversing the polynomials in degree $D$ shows that
$$
 f(t)=\sum_{i\in S}i!t^{D-d_i},\qquad
 g(t)=\sum_{i\in T}i!t^{D-d_i}
$$
satisfy $fg=h^2$ with $h\in\mathbb Q[t]$ and $h(0)=A$, choosing the sign accordingly. In fact $h\in\mathbb Z[t]$ by Gauss's lemma. Directly, if a prime divided the least positive denominator of $h$, clearing it and reducing the square modulo that prime would force every cleared coefficient to vanish modulo the prime.

We have the integer polynomial identity
$$
                (f-g)^2=(f+g-2h)(f+g+2h).                     \tag{2}
$$
The second factor has constant coefficient $4A$. The first nonzero coefficient of $f-g$ is a signed sum $B$ of the factorials at the highest weight where the sets differ. It is nonzero by dominance of the largest factorial. If its degree is $j$, the left side of (2) starts at degree $2j$ with coefficient $B^2$. Therefore the first factor starts at degree $2j$ and
$$
                              4A\mid B^2.
$$
As $n!\mid A$, every prime up to $n$ divides $B$. But $B$ has at most $2s$ terms and every index appearing in it is at most $(1-\eta)N\le(1-\eta/2)n$ eventually, since $n/N\to1$. This contradicts Section 1.

## What this controls

For each fixed $s$, any two distinct square sums of at most $s$ terms with the same maximum $N$ must have their largest differing index $N-o(N)$ as $N\to\infty$. The proof leaves open both a cluster of differing indices near $N$ and a sequence of isolated solutions at different maxima. It does not assert uniformity as $s$ grows.

## 4. Extension to every rational perfect-power ratio

Under the same hypotheses, for sufficiently large $N$ no two **distinct** sets have $F(T)/F(S)$ equal to a $k$-th power in $\mathbb Q$ for any $k\ge2$. This includes a simultaneous assertion over exponents.

First swap the sets if necessary to have $F(T)>F(S)$. The ratio differs from 1 by at most $(N!)^{-\eta+o(1)}$, since all differences are at indices $\le(1-\eta)N$. If it equals $(u/v)^k$ for coprime positive integers $u>v$, then $v^k\mid F(S)$, $v\le (2N!)^{1/k}$ and
$$
             (u/v)^k-1\ge 1/v\ge(2N!)^{-1/k}.
$$
So on any counterexample sequence $k$ is bounded, and we may fix it after extraction.

Use the notation of Section 2. Now $W=F(S)^{(k-1)/k} F(T)^{1/k}$ is an integer, since $W=F(S)u/v$. In Section 3 replace the two binomial exponents by $(k-1)/k$ and $1/k$. Their sum is 1, so the same truncation, size and divisibility arguments give $WA^L=P$ eventually. Raise to $k$, split by weight, rescale and reverse. This gives
$$
                     h^k=f^{k-1}g,\qquad h(0)=A
$$
with $h\in\mathbb Z[t]$ by the same denominator argument. One may take the sign with $h(0)=A$ for even $k$.

Let $j\ge1$ be the least degree in $g-f$ and write $g-f=t^j B(t)$, $B(0)\ne0$. Comparing $h^k-f^k=f^{k-1}(g-f)$ shows that $h-f=t^j E(t)$ with $kE(0)=B(0)$, since the other factor in the difference of powers has constant $kA^{k-1}\ne0$. The binomial expansion gives
$$
 f^{k-1}(B-kE)
     =t^j\binom{k}{2}f^{k-2}E^2 + t^{2j}R(t)
$$
with integral $R$. Hence $t^j\mid B-kE$. At degree $j$ we obtain
$$
      A [t^j](B-kE)=\binom{k}{2} E(0)^2,\qquad
      2kA [t^j](B-kE)=(k-1)B(0)^2.
$$
For $k=2$ this recovers $4A\mid B(0)^2$. For general fixed $k$, every prime up to $n$ outside the finitely many divisors of $k-1$ divides $B(0)$. Section 1 still applies if a fixed finite set of primes is omitted, since their total log cost is constant. This is the required contradiction.

This result is about ratios. If both sums are powers of the same exponent they fall under it, as do two powers whose exponents share a prime divisor. No implication for a pair of coprime exponents follows from the ratio condition alone.

## Verification scope

[TopCoefficient.lean](../spectral/TopCoefficient.lean) verifies the coefficient obstruction starting directly from $h^k=f^{k-1}g$ in $\mathbb Z[t]$, $f(0)=h(0)=A\ne0$. The exponent is represented by a natural number plus two. The code derives the second order quotient by induction and uses multiplicativity of trailing coefficients to recover $2kA\mid(k-1)B(0)^2$. The analytic estimates and construction of the polynomial relation remain on paper.

Run `python -B -S -O experiments/top_coefficient_controls.py` to check 576 coefficient identities in degrees $k=2,\ldots,17$ and 58,240 signed prefix steps independently.
