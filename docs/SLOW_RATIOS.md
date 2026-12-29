# Three moving factorials with a slowly growing index ratio

The [prime separation argument using residue classes](POWER_RANGE.md) extends the result to $a\ge N^{39/40}$.

**Theorem (paper proof for review).** Fix $c\in\mathbb Z_{>0}$. There is no sequence of solutions
$$
 c+a!+b!+N!=y^k,\qquad 1\le a<b<N,\quad y,k\ge2,\quad k\notin\{2,4\},
$$
with $a\to\infty$ and
$$
           M\log(2M)=o(\log a),\qquad M=N/a.                   \tag{1}
$$
In particular for any fixed $\epsilon>0$ the range $a\ge N/(\log N)^{1-\epsilon}$ has only finitely many such tuples. This includes the four-term problem starting at 1 by setting $c=1$. It does not exclude squares.

The [comparable-tail theorem](COMPARABLE_TAILS.md) handles bounded $M$. Pass to a subsequence with $M\to\infty$. The [spectral shift estimate](../spectral/Results.lean) applied at $N$ with shift $c+a!+b!\le(c+2)b!$ gives $N\le25b$ eventually. Thus $B=b/a$ satisfies $M/25\le B<M$. Use
$$
     x=a!,\qquad z=b!,\qquad w=N!,\qquad H_0=\log x .
$$
All three upper-case weights $1,B,M$ refer to multiples of $H_0$ on the log scale. The ratios $B,M$ can vary at every step.

## 1. Nonvanishing with growing degree

Pass to a subsequence on which $N/b\to r\in[1,25]$ and $(N-b)/a$ has a limit in $[0,\infty]$. If $(N-b)/a\to0$, use the two variables $x,z+w$ of weights $1,B$. Otherwise use $x,z,w$ of weights $1,B,M$. Call these the merged and separate cases.

**Claim.** A nonzero integer polynomial, allowed to vary with the indices, is eventually nonzero at these inputs whenever its degree in the first variable is $O(M)$, its degrees in the other variables are bounded, and its coefficients have log absolute values at most $(\log a)^{O(1)}$ when nonzero.

### Isolating the leading terms

A monomial of weight $u=i+jB+hM$ evaluates to an integer with log $uH_0+o(H_0)$ uniformly within the stated degrees. In the merged case set $h=0$ and use $(z+w)^j$. Indeed Stirling's formula gives total error $O(aM\log(2M))=o(H_0)$ before merging. Merging adds $o(H_0)$ since $N-b=o(a)$.

For every $p\le a$ put $m_p=\min(v_p(x),v_p(z)/B,v_p(w)/M)$. We have
$$
       \sum_{p\le a}|m_p-a/p|\log p=O(a),\qquad
       \sum_{p\le a}m_p\log p=H_0+O(a).                       \tag{2}
$$
Use $v_p(n!)=n/p+O(n/p^2+1)$ and divide by $n/a$ before taking the minimum. Each monomial of weight $u$ has order at least $u m_p$, also after merging.

Suppose vanishing occurs infinitely often. Combine like terms and restrict to the nonzero coefficients. Let $u_*$ be the maximum weight. We may pass to a subsequence on which all terms of weight $u_*-o(1)$ form a fixed nonempty list of pairs $(j,h)$ with one exponent $i$ for each pair, and all remaining terms have weight at most $u_*-\eta$ for some fixed $\eta>0$. Indeed there are boundedly many pairs, and at each pair only the largest $i$ can lie within $1/2$ of the maximum. Take limits of those gaps, allowing $+\infty$.

The sum over this list must be **exactly zero** eventually. If the least weight on the list is $u_0$, each term is divisible by $\prod_{p\le a}p^{\lfloor u_0 m_p\rfloor}$. By (2) the log of this divisor is $u_*H_0+o(H_0)$, since $u_0=O(M)$ and $Ma=o(H_0)$. The remaining terms sum in absolute value to at most $\exp((u_*-\eta/2)H_0)$ eventually, by the uniform size estimate and the bounds for coefficients and term count.

### Separating the leading terms by a prime

We find a prime $p$ in $[0.55a,0.8a]$ not dividing any coefficient on the list at which exactly one listed term has smallest $p$-adic order. This contradicts the zero sum. We use intervals of length $\gg a/B$ in this range. Any such interval contains primes with total log weight $\gg a/B$ by the [prime number theorem with log error, Theorem 11.5 at modulus 1](https://kskedlaya.org/ant/chapter-11.html), since $B=o(\log a)$. Removing the listed coefficients costs only $(\log a)^{O(1)}$.

Here $p^2>N$ eventually, and $v_p(x)=1$. In the merged case,
$$
 v_p(z+w)\ge\lfloor b/p\rfloor,\qquad
       \lfloor b/p\rfloor-B\ \longrightarrow\ \infty
$$
uniformly. The order of each term is its weight plus $j(v_p(z+w)-B)$. Thus the least $j$ wins uniquely.

In the separate case write $L_{jh}=jB+hM$. The order of a listed term equals
$$
       u_*+o(1)+(a/p-1)L_{jh}-j\{b/p\}-h\{N/p\}.              \tag{3}
$$
After passing to a subsequence, take the nonempty sublist whose $L_{jh}$ are within bounded distance of the least $L_{jh}$ on the list. All other differences tend to infinity, so (3) puts the minimum on this sublist uniformly. A singleton finishes the proof.

For two or more pairs on this sublist, $j+rh$ is constant there since $B\to\infty$. Thus $r=u/v$ is rational in lowest terms with positive integers $u\ge v$. All pair differences are integer multiples of $(-u,v)$. The quantity
$$
                   \lambda_a=vM-uB
$$
is bounded, so pass to a further subsequence with $\lambda_a\to\lambda$. If one pair differs from another by $l(-u,v)$, $l\ne0$, their first exponents differ by $-l\lambda+o(1)$ since the weights differ by $o(1)$. Their orders consequently differ by
$$
              l\big(v\lfloor N/p\rfloor-u\lfloor b/p\rfloor-\lambda\big)+o(1).
$$
It suffices to choose an interval of the indicated length where the integer inside the comparison stays a positive distance from $\lambda$.

* If $r>1$, let $m=\lfloor 1.5 B\rfloor$ and use the variable $s=b/p\in[m,m+1)$. The image of this interval under $s\mapsto (N/b)s$ has length tending to $r>1$. There are two subintervals of lengths bounded below by a positive constant on which $\lfloor(N/b)s\rfloor$ takes different constant values. For example, trim to the first $1+\gamma$ units of image with $0<\gamma<\min(1,r-1)$ and split at integers. At least two pieces have length at least $\gamma/2$. As $\lfloor b/p\rfloor=m$, one piece gives distance at least $1/2$ from $\lambda$. Its inverse image in the $p$ coordinate has length $\gg b/B^2=a/B$ and lies close to $2a/3$.
* If $r=1$, $u=v=1$ and $\lambda>0$ by the separate-case choice. A noninteger $\lambda$ has fixed positive distance to the integers. For an integer $\lambda\ge1$, take $m=\lfloor1.5B\rfloor$ and $s\in[m+0.8,m+0.9]$. Then $N/p=s+\lambda_a s/B=s+1.5\lambda+o(1)$, so $\lfloor N/p\rfloor-m\ge\lambda+1$ eventually. This again gives length $\gg a/B$.

Endpoints may be trimmed by a fixed fraction to stay inside a floor interval. We have made all orders on the sublist distinct, proving the claim.

## 2. Fixed prime roots and eighth powers

First suppose a fixed odd prime $q$ divides the exponents along a subsequence. Put $Y=y^{k/q}$. Persistence of prime orders in $c$ implies $c=v^q$. At primes $p\le a$ with $p\not\equiv1\bmod q$ outside divisors of $qv$, $Y\equiv v\bmod p$ by uniqueness. These good primes have proportion $\delta=(q-2)/(q-1)\ge1/2$ in reduced classes.

Alternatively if $8\mid k$, take $q=2$, $c=u^8$, $v=u^4$ and $Y=y^{k/2}$. At odd primes up to $a$ outside divisors of $u$ with $p\not\equiv1\bmod8$, $Y\equiv v\bmod p$ since the order of $y^{k/8}/u$ divides 4. Now $\delta=3/4$.

Write $\mathbf X$ for the two or three factorial variables selected in Section 1, $d$ for their number and $\mathbf x$ for their inputs. In either case $Y^q=D(\mathbf x)$ for $D=c+\sum X_i$. Take
$$
    t=3000M,\quad U=3300M,\qquad
    H=hM,\quad h=\begin{cases}3125&q\ge3,\\3200&q=2.\end{cases}
$$
Form $P(\mathbf X,T)=\sum_{i=0}^{q-1}P_i(\mathbf X)T^i$ with monomials of each $P_i$ of weight in $[t,H-M)$. Require vanishing of all coefficients of weights below $U$ after substituting
$$
                  T=v(1+\textstyle\sum X_i/c)^{1/q}.
$$

Let $A(l)$ count monomials of weight below $l$. With $W$ the product of the variable weights, the unit-cube estimate gives
$$
 \frac{l^d}{d! W}\le A(l)\le\frac{(l+3M)^d}{d! W}.
$$
Since $q(h-1)^d>(q-1)3003^d+3303^d$ for $d=2,3$ in both cases, the number $q(A(H-M)-A(t))$ of unknowns exceeds $A(U)-A(t)$, the number of equations. For $h=3125$ it suffices to check $q=3$ since $(h-1)^d>3003^d$.

**Coefficient sizes.** Both counts are $O(M)$, since every variable except the first has weight at least $M/25$. Each series coefficient used involves total degree $O(M)$. In the $i$-th power of the substituted series, use the coefficients of $(1+\sum X_i/c)^{i/q}$. A common denominator divides $(qc)^L L!$ for $L=\lceil U\rceil$. After clearing it the entry logs are $O(M\log(2M))$ by the binomial formula. Take a full-rank square minor and one extra column. Cramer's rule, setting the extra coordinate to the determinant and unused coordinates to zero, gives a nonzero integral solution of log height $O(M^2\log(2M))$. If the rank is zero take a coordinate vector.

The resultant of $P$ and $T^q-D$ in $T$ is a nonzero integer polynomial by Eisenstein at $D$ and $\deg_T P<q$. Its first degree is $O(M)$ and other degrees $O(1)$. Its coefficient logs are $(\log a)^{O(1)}$ by the fixed determinant size and (1). Section 1 therefore gives $P(\mathbf x,Y)\ne0$ eventually.

The support and size estimates, using $\log Y=(M/q)H_0+o(H_0)$, give
$$
             \limsup\frac{\log |P(\mathbf x,Y)|}{M H_0}\le h.
$$
At all primes $p\le a$, this integer has order at least $\lfloor t m_p\rfloor$. At good primes with $p>L$ outside divisors of $qv$, truncate the root series in total degrees $<L$. Its coefficients are $p$-integral and all monomials of total degree $\ge L$ have weight at least $U$. The [root-lifting argument](BIVARIATE_TAILS.md#4-size-and-local-divisibility) gives order at least $\lfloor U m_p\rfloor$. Discarding $p\le L$ from the good set costs $O(a\log(2M))=o(H_0)$ in the sum of $m_p\log p$. By (2) and the prime number theorem in the fixed good classes their remaining weight is $(\delta+o(1))H_0$. Consequently
$$
             \liminf\frac{\log |P(\mathbf x,Y)|}{M H_0}
                       \ge 3000+300\delta>h .
$$
This is the desired contradiction.

## 3. Varying odd primes

If no fixed odd prime occurs infinitely often and the exponents are not divisible by 8, pass to odd prime divisors $q\to\infty$ and put $Y=y^{k/q}$. A fixed prime order in $c>1$ persists, so $c=1$. The factorization of $Y^q-1$ at 2 gives $\log Y\gg a$, hence $q=O(M\log a)=O((\log a)^2)$.

For completeness we can now use just the first factorial variable. Set $i=\lfloor B/2\rfloor$ and $l=2i+1$. Take the [one-variable forms](TWO_TAIL_EXPONENTS.md#interpolation-with-the-actual-order-supplied-by-the-second-factorial) $A_i(X),B_i(X)$ of degree exactly $i$ with
$$
                 A_i(X)+B_i(X)(1+X)^{1/q}=O(X^l).
$$
They can be chosen integral with log height $O(l^2\log(2ql))$. Indeed multiply the interpolation weights by the product of all pairwise differences of the integer nodes $qj,qj+1$, $0\le j\le i$, performing interpolation in the exponents divided by $q$. The common scaling cancels all denominators, and expansion of $(1+X)^j$ adds $O(l)$ to coefficient logs. The two highest coefficients are nonzero. This log bound is $(\log a)^{O(1)}$, so $|A_i(x)|/|B_i(x)|\le\exp((\log a)^{O(1)})$ by dominance of their leading terms. Thus $A_i(x)+Y B_i(x)\ne0$ for large $a$. Its log absolute value divided by $BH_0$ is at most $1/2+o(1)$ because $M/B\le25$ and $q\to\infty$.

At primes $p\le a$ outside $p\equiv1\bmod q$, $p=q$ and $p\le l$, the root is congruent to 1 modulo $p$. As $z+w$ is a multiple of $b!$, the one-variable contact gives order at least
$$
             \min(l v_p(a!),v_p(b!))\ge\min(l,B)m_p .
$$
By the [uniform progression argument](TWO_TAIL_EXPONENTS.md#3-uniformity-over-primes), the primes in the excluded class contribute $o(H_0)$ in (2). Here $q=O((\log a)^2)$, so on the interval $[\exp((\log a)^{1/4}),a]$ use the same Siegel–Walfisz theorem with log exponent 8 for the modulus bound. The other exclusions also cost $o(H_0)$. Since $\min(l,B)/B\to1$, the log size divided by $BH_0$ is at least $1-o(1)$, a contradiction. This completes the theorem.

The bound (1) is used for the separation of leading weights on the scale $\log(a!)$. The proof does not extend by this argument to $a=N^\alpha$ with fixed $\alpha<1$.

## Checks

[SlowRatio.lean](../spectral/SlowRatio.lean) checks the strict size and dimension margins from the simplex bounds and the integer-offset case of the floor separation identity. Run `python -B -S -O experiments/slow_ratio_controls.py` to exercise 189 separate and 12 merged examples and the four volume budgets. These tests use finite arithmetic examples to check the separation mechanism. The asymptotic estimates and existence of primes in moving intervals remain on paper.
