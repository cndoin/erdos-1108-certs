# A power range for three moving factorials

**Theorem (paper proof for review).** Fix $c\in\mathbb Z_{>0}$. There are only finitely many tuples
$$
 c+a!+b!+N!=y^k,\qquad N^{39/40}\le a<b<N,\quad y,k\ge2,\quad k\notin\{2,4\}.
$$
In particular this applies to the four-term problem starting at 1. Since fourth powers are squares, the remaining finiteness question for perfect-power values in this range concerns squares.

We use a different nonvanishing argument from the [slow-ratio result](SLOW_RATIOS.md). At carefully chosen primes, the smallest exponent of the first variable for each fixed pair of other exponents suffices. No isolation of terms with nearly equal real weights is needed.

## 1. Parameters

Suppose an unbounded sequence of solutions exists. Let $x=a!$, $z=b!$, $w=N!$, $B=b/a$, $M=N/a$. We have $a\to\infty$ and
$$
 M\le a^{1/39},\qquad M/25\le B<M
$$
eventually, by the [spectral shift estimate](../spectral/Results.lean) at $N$ with $c+a!+b!\le(c+2)b!$. The [comparable-tail theorem](COMPARABLE_TAILS.md) allows us to pass to $M\to\infty$. After extraction, assume $N/b\to r\in[1,25]$.

* If $r>1$, take inputs $(x,z,w)$ of weights $(1,B,M)$.
* If $r=1$, take inputs $(x,z+w)$ of weights $(1,B)$. This includes $N-b$ much larger than $a$.

Write $d$ for the number of inputs and $H_0=\log x$. Each input of weight $R$ has log size at most $(40/39+o(1))RH_0$ by Stirling, using $M/B\to1$ in the merged case. Also put
$$
 m_p=\min(v_p(x),v_p(z)/B,v_p(w)/M),\qquad p\le a.
$$
Each input has order at least $R m_p$. As in [the preceding argument](SLOW_RATIOS.md#1-nonvanishing-with-growing-degree),
$$
 \sum_{p\le a}|m_p-a/p|\log p=O(a),\qquad
 \sum_{p\le a}m_p\log p=H_0+O(a).                              \tag{1}
$$
These follow from Legendre's formula after dividing each order by the corresponding weight. No boundedness of $M$ is needed.

## 2. A uniform nonvanishing lemma

For any sequence of nonzero integer polynomials in these inputs, of degree $O(M)$ in the first variable, bounded degrees in the others and coefficient log heights at most $a^{1/10}$, their evaluations are eventually nonzero. Here log height means the log of the maximum absolute coefficient.

Suppose instead that the evaluations vanish along a subsequence. In the three-variable case take each pair $(j,h)$ of exponents of $z,w$ occurring in the polynomial. Keep only the smallest first exponent $i_{jh}$ for each such pair, remembering its nonzero coefficient. In the merged case keep $i_j$ analogously. Pass to a subsequence with a fixed list of pairs or indices, since their number and degrees are bounded. The exponent values $i_{jh}$ can still vary.

We use a prime $p$ with
$$
   p^2>N,\qquad L=\lfloor a/p\rfloor\ge1
$$
which divides none of the kept coefficients. All omitted terms have strictly higher order than the kept term with the same other exponents. We prove that exactly one kept term has minimum order, a contradiction.

**Prime supply.** We use the [prime number theorem in short intervals of Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3). For intervals below of length $\gg a^{38/39}$ at scale a fixed positive multiple of $a$, or length $\gg a/(\log a)^4$ at scale $a/(\log a)^2$, the sum of $\log p$ over primes in the interval is asymptotic to its length. Both lengths exceed the required power $17/30+1/100$ of the left endpoint. They also exceed the total log cost $O(a^{1/10})$ of removing the kept coefficients. These scales ensure $p^2>N$. All interval constants can depend on the fixed exponent list and limiting ratios.

### 2.1 Separate case

Choose a fixed prime integer $L$ greater than the maximum absolute difference of the $h$ exponents and greater than 2. Work in the variable $s=a/p$ on $L<s<L+1$. For a kept term the order is
$$
               L i_{jh}+j\lfloor Bs\rfloor+h\lfloor Ms\rfloor.       \tag{2}
$$
For each nonzero pair difference $(J,H)$ on the list, set $\Delta=JB+HM$. Pass to a subsequence so that for every difference, $\Delta$ either stays bounded or tends to infinity in absolute value.

For an unbounded difference, equality of the two orders implies
$$
                 |L(i_{jh}-i_{j'h'})+\Delta s|\le |J|+|H|.
$$
For each such comparison remove its interval of length at most $2(|J|+|H|)/|\Delta|=o(1)$ from $(L,L+1)$. Finitely many removals leave an interval of length bounded below by a positive constant, possibly moving with the indices. If there are no bounded differences, choose the prime there. The change of variables $p=a/s$ gives an interval of length $\gg a$.

Any remaining nonzero difference satisfies $J+rH=0$ since $B\to\infty$. Thus $r=u/v>1$ is rational in lowest terms, and every such difference is $l(-u,v)$ with $0<|l|<L$. For these pairs it suffices to have
$$
                v\lfloor Ms\rfloor-u\lfloor Bs\rfloor
                         \not\equiv0\pmod L.                         \tag{3}
$$
Indeed $L$ is prime, and reduction of the difference of (2) modulo $L$ then gives a nonzero residue independent of the first exponents.

Inside the surviving interval choose a whole cell $m\le Bs<m+1$. The range of $Ms$ there has length $M/B\to r>1$. For fixed $0<\gamma<\min(1,r-1)$ its first $1+\gamma$ units contain parts of two consecutive unit cells each of length at least $\gamma/2$ (split at the integers). These give consecutive values of $\lfloor Ms\rfloor$ while $\lfloor Bs\rfloor=m$. At least one choice satisfies (3), since $v\le |H|<L$. After trimming endpoints the resulting $s$ interval has length $\gg1/B$ and maps to a prime interval of length $\gg a/B\ge a^{38/39}$ up to a fixed factor. This proves nonvanishing in the separate case.

### 2.2 Merged case

Write $z+w=zD$ with $D=1+\prod_{b<i\le N}i$. We arrange $p\nmid D$ so the orders are
$$
                       L i_j+j\lfloor Bs\rfloor.
$$
If $N-b\le a/(\log a)^2$, take $L=1$. Since $\log D\le\log2+(N-b)\log N=o(a)$, primes dividing $D$ can be discarded in an interval of length $\gg a$.

Otherwise take $L=\lceil 2(\log a)^2\rceil$ (primality of $L$ is not needed here). Then $p<a/L<N-b$, so $p$ divides the product of the consecutive factors and $p\nmid D$ automatically.

In either case $s\in(L,L+1)$. For each pair $j\ne j'$ the equality of orders is confined to an interval of length at most $2/B$ by replacing $\lfloor Bs\rfloor$ by $Bs$ with error at most one. The surviving interval again has length bounded below by a positive constant. Its image has length $\gg a/(L+1)^2$, so a prime exists in both cases. This finishes the proof of the lemma.

## 3. Fixed odd prime divisors and the eighth-power case

If a fixed odd prime $q$ divides $k$ on a subsequence put $Y=y^{k/q}$. Then $c=v^q$ for a fixed positive integer $v$ by persistence of the prime orders of $c$. At primes $p\le a$ outside divisors of $qv$ with $p\not\equiv1\bmod q$, the order of $Y/v$ modulo $p$ divides $\gcd(q,p-1)=1$. Thus $Y\equiv v\bmod p$ at good primes of proportion $\delta=(q-2)/(q-1)\ge1/2$ in reduced classes.

If $8\mid k$ along a subsequence take $q=2$, $Y=y^{k/2}$, $c=u^8$ and $v=u^4$. The order of $y^{k/8}/u$ divides 4 for every odd $p\le a$ outside the divisors of $u$ with $p\not\equiv1\bmod8$. This again gives $Y\equiv v\bmod p$ with good proportion $\delta=3/4$.

Write $D(\mathbf X)=c+\sum X_i$ for the $d$ input variables of Section 1. In both cases $Y^q=D(\mathbf x)$. Choose
$$
 t=3000M,\qquad U=4200M,\qquad H=hM,\qquad
 h=\begin{cases}3505&q\ge3,\\3750&q=2.\end{cases}
$$
Use the linear system in [Section 2 of the slow-ratio proof](SLOW_RATIOS.md#2-fixed-prime-roots-and-eighth-powers). Thus $P(\mathbf X,T)=\sum_{i<q}P_i(\mathbf X)T^i$ has input monomials of weights in $[t,H-M)$ and
$$
             P(\mathbf X,v(1+\textstyle\sum X_i/c)^{1/q})
$$
has no terms of weight below $U$. The unit-cube volume bound applies as the sum of input weights is at most $3M$. The two strict margins needed here are
$$
       q(h-1)^d>(q-1)3003^d+4203^d,\qquad
          \frac{40h}{39}<3000+1200\delta.                         \tag{4}
$$
For the first inequality the minimum differences at $d=2,3$ are respectively $1132821,657468711$ for $q\ge3$ and $1426784,4056443044$ for $q=2$. The first margin gives strictly more unknowns than conditions. As in that proof, clearing denominators and using minors gives a nonzero integer solution of log height $O(M^2\log(2M))$. The resultant with $T^q-D$ is nonzero by Eisenstein and has first degree $O(M)$, other degrees $O(1)$ and log height $O(M^2\log(2M))=o(a^{1/10})$. The lemma in Section 2 therefore proves that $P(\mathbf x,Y)$ is eventually a nonzero integer.

Its log absolute value divided by $MH_0$ has limsup at most $40h/39$ by Section 1, the support condition, $\log Y\le(40/39+o(1))MH_0/q$ and the coefficient bound.

**Keeping small primes.** We must not drop all primes below the growing truncation degree. For $p\nmid q$ every coefficient $\binom{i/q}{j}$ is $p$-integral. Among the $j$ factors $i-lq$ for $0\le l<j$ at least $\lfloor j/p^e\rfloor$ are divisible by $p^e$, for each $e\ge1$, which pays for the denominator $j!$. This includes the case of a zero factor. Multinomial expansion introduces no additional denominator, and $p\mid c$ is already excluded from the good set.

Consequently every prime $p\le a$ supplies order at least $\lfloor t m_p\rfloor$ by support, and every good prime supplies at least $\lfloor U m_p\rfloor$ by the [truncated root argument](BIVARIATE_TAILS.md#4-size-and-local-divisibility), now using the integrality just proved. By (1) and the prime number theorem in fixed classes, the good primes carry weight $(\delta+o(1))H_0$. Taking floors costs $O(a)$ in log size. The liminf of the same normalized log absolute value is therefore at least $3000+1200\delta$, contradicting (4).

## 4. Odd prime divisors tending to infinity

It remains to consider odd primes $q\mid k$ with $q\to\infty$. We must have $c=1$, since otherwise a fixed positive prime order in $c$ persists. Put $Y=y^{k/q}$. The factorization of $Y^q-1$ at 2 gives $\log Y\gg a$, hence $q=O(M\log a)$.

Use the one-variable interpolation forms in [Section 3 of the slow-ratio proof](SLOW_RATIOS.md#3-varying-odd-primes) with $i=\lfloor B/2\rfloor$, $l=2i+1$. Their log height is $O(l^2\log(2ql))=o(a)$, so their equal degrees and nonzero leading coefficients imply $A_i(x)+YB_i(x)\ne0$ eventually. The limsup of its log absolute value divided by $BH_0$ is at most $1/2$ since $M/B\le25$ and $q\to\infty$.

The sum of $(\log p)/p$ over primes $p\le a$ with $p\equiv1\bmod q$ is $o(\log a)$. For $q\le(\log a)^2$ use the [uniform progression argument](TWO_TAIL_EXPONENTS.md#3-uniformity-over-primes) with modulus exponent 8 on $[\exp((\log a)^{1/4}),a]$. For larger $q$ the sum over all integers $1+jq\le a$, $j\ge1$, is at most $(\log a)(1+\log a)/q=O(1)$. The prime $q$ itself costs $O(a)$ in (1).

At all remaining primes $p\le a$ we have $Y\equiv1\bmod p$ and the binomial coefficients are $p$-integral even for $p\le l$. Since $b!\mid z+w$, one-variable contact gives order at least $\min(l v_p(x),v_p(z))\ge\min(l,B)m_p$. Thus the liminf of the normalized log size is at least 1, a contradiction. Every $k\ge2$ outside $\{2,4\}$ is covered by the cases above after subsequence extraction. This concludes the paper proof.

The argument depends on both the finite height margin in (4) and the bound on growing coefficients. It leaves $a<N^{39/40}$ open in general, along with the square problem and unrestricted powerful values.

## Checks

[PowerRange.lean](../spectral/PowerRange.lean) verifies both inequalities in (4) from the volume bounds, the choice between two consecutive floor values, and the use of (3) to separate orders for arbitrary first exponents. The existence of the prime, coefficient bounds, interpolation and limiting arguments above remain on paper.

Run `python -B -S -O experiments/power_range_controls.py` for 17,280 integer order comparisons (including 53 cells where the first floor choice is discarded), 6,150 generalized binomial coefficients and the finite margins. The examples check the arithmetic mechanism independently of the asymptotic range.
