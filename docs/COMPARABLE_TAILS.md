# Perfect powers with any fixed number of comparable moving factorials

**Theorem (paper proof for review).** Fix $s\ge1$, a real $C\ge1$ and a positive integer $c$. There are only finitely many tuples
$$
 c+n_1!+\cdots+n_s!=y^k,\qquad
 1\le n_1<\cdots<n_s\le C n_1,\qquad y\ge2,\quad k\ge2,\quad k\notin\{2,4\}.
$$
All exponents are included simultaneously subject to the two exceptions. The constants are fixed before taking a sequence. For instance, in the four-term family $1+a!+b!+N!$ with $a\ge\eta N$ for any fixed $\eta>0$, only squares need to be considered for finiteness of perfect-power values. A fourth power is a square.

This extends the [two-variable argument](BIVARIATE_TAILS.md). For more variables it would be false to assume the factorials satisfy no polynomial relations. Consecutive factorials $x=a!$, $z=(a+1)!$, $w=(a+2)!$ already satisfy $xw=z(z+x)$. Instead we work modulo all relations that persist on a subsequence. We also obtain necessary branch distributions for squares and fourth powers.

## 1. A graded algebra on a subsequence

Consider any sequence of ordered index sets as above with $a=n_1\to\infty$. After passing to a subsequence let $n_i/a\to R_i\in[1,C]$. Write $x_i=n_i!$, $H_0=\log(a!)$, so that $\log x_i/H_0\to R_i$. Give $X^\nu$ weight $\sum_i R_i\nu_i$. For $p\le a$ define
$$
 m_p=\min_i v_p(x_i)/R_i.
$$
For primes in any fixed union of reduced classes of proportion $\delta$,
$$
            \sum_{p\le a,\ \mathrm{selected}}m_p\log p
                  =(\delta+o(1))H_0.                            \tag{1}
$$
This follows from the same [Legendre and prime number theorem estimate](BIVARIATE_TAILS.md#1-setup-and-factorial-weights), since there are only finitely many $i$ and $n_i=O(a)$. The error in replacing $m_p$ by $a/p$ has total absolute log weight $o(H_0)$. In particular the replacement is valid even on varying subsets of primes. Deleting finitely many fixed primes or taking floors after multiplication by a fixed constant changes (1) by $o(H_0)$.

Enumerate the countably many rational polynomials in $X_1,\ldots,X_s$. Successively restrict to an infinite subsequence on which each polynomial is always zero or always nonzero on evaluation at the factorials. Taking an increasing diagonal subsequence makes this dichotomy eventual for every fixed polynomial. Let $I$ be the ideal of polynomials eventually zero. It is prime by the dichotomy.

**The ideal $I$ is homogeneous for the real weights $R_i$.** Clear denominators in a relation and collect the monomials of largest weight $w$ in $G_w$. On evaluation every such term is divisible by
$$
                     \prod_{p\le a}p^{\lfloor w m_p\rfloor}.
$$
Its log is $(w+o(1))H_0$ by (1). If $G_w(x)$ were nonzero infinitely often, its absolute value there would exceed the sum of the absolute values of all lower terms eventually, since those have a fixed positive weight gap. Thus $G_w\in I$. Subtract it and repeat. We have a graded domain $A=\mathbb Q[X_1,\ldots,X_s]/I$. A nonzero class evaluates to a nonzero number eventually. The same applies to any fixed nonzero element of its fraction field $K$.

## 2. The root extension and the number of monomials

Let $D=c+\sum_i X_i$ in $A$. For every integer $q\ge2$, $D$ is not a $q$-th power in $K$. If $D Q^q=P^q$ with nonzero $P,Q\in A$, compare the highest homogeneous parts. Since $A$ is a domain, this gives
$$
        \left(\sum_{i:R_i=R_s}X_i\right)Q_{\rm top}^q=P_{\rm top}^q.
$$
The sum here is a nonzero class because its evaluations are positive. Thus the sum of the top group of factorials would eventually be a rational $q$-th power, hence an integer $q$-th power by coprimality. This contradicts [Brindza and Erdős, Theorem 1, p. 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6600AEB6CBA4CE2449231E9796E82BDC/S1446788700033255a.pdf/div-class-title-on-some-diophantine-problems-involving-powers-and-factorials-div.pdf#page=2). The group size is fixed and its minimum tends to infinity.

It follows that $T^q-D$ is irreducible over $K$ for prime $q$. Indeed a proper factor would give a root of degree $e<q$, whose field norm $z$ satisfies $z^q=D^e$. As $\gcd(e,q)=1$, Bézout gives a $q$-th root of $D$ in $K$. We will also use $q=4$. There is no linear factor. In a factorization $(T^2+rT+b)(T^2-rT+d)$ we would have $r(d-b)=0$. For $r=0$ comparison gives $D=b^2$ and for $d=b$ it gives $D=-b^2$, impossible by positive rational evaluations.

Write $A_{<u}$ for the subspace spanned by weights below $u$. There exist an integer $1\le l\le s$ and a constant $\kappa>0$ with
$$
                    \dim A_{<u}\sim\kappa u^l.                 \tag{2}
$$
Here is a direct argument valid for irrational weights as well. Use a monomial order, for instance degree lexicographic. Keep the monomials that are not leading monomials of members of $I$. They are independent modulo $I$ and span by reduction. Each reduction preserves weight because one can use the homogeneous component containing the leading monomial. The discarded exponent vectors form an upward closed subset of $\mathbb N^s$ with finitely many minimal elements. Indeed an infinite sequence has an infinite subsequence nondecreasing in each coordinate by successive one-coordinate extraction, ruling out an infinite antichain. Choose an integer $M$ larger than all coordinates of these minimal elements. Partition vectors by specifying which coordinates are at least $M$ and fixing the others at values below $M$. Membership in the kept set is constant on each cell. A kept cell with $j$ free coordinates contributes asymptotically $u^j/(j!\prod_{\rm free}R_i)$ by comparing unit cubes with the weighted simplex, including the constant offset of the cell. The largest such $j$ gives (2). It is positive since no nonzero univariate rational polynomial vanishes eventually at $a!$.

## 3. A bound on the weight of a prescribed root

Suppose $Y^q=c+\sum_i x_i$ along our sequence, with $q$ prime or 4, and let $v$ be a fixed nonzero integer satisfying $v^q=c$. Then
$$
 \limsup\frac{1}{H_0}
   \sum_{\substack{p\le a\\Y\equiv v\bmod p}}m_p\log p\le\frac1q.       \tag{3}
$$
If this fails, start with a subsequence on which the ratio exceeds a fixed $\delta>1/q$ and make the extractions of Section 1 on that sequence. Equivalently, by the uniform replacement of $m_p$ with $a/p$, one can first select a violating subsequence using only the sums of $(\log p)/p$ divided by $\log a$.

Choose $1/q<\beta<\delta$ and then a small fixed $\epsilon>0$ so that
$$
        q\left((1+\beta\epsilon)^l-1\right)>(1+\epsilon)^l-1 .
$$
This holds near zero by comparing derivatives, since $q\beta>1$. For large fixed $t$, set $B=(1+\beta\epsilon)t$ and $U=(1+\epsilon)t$. For
$$
     P(X,T)=\sum_{h=0}^{q-1} P_h(X)T^h,
$$
allow the kept monomials of weights in $[t,B-R_s)$ for each $P_h$. Impose the vanishing **in $A$** of the components of weights below $U$ in
$$
              P\left(X,v(1+\textstyle\sum_i X_i/c)^{1/q}\right).
$$
Only a finite truncation of the series is needed as all weights are at least 1 on the variables. There are no components below $t$. By (2) the number of unknowns
$q(\dim A_{<B-R_s}-\dim A_{<t})$ exceeds the number of conditions $\dim A_{<U}-\dim A_{<t}$ for sufficiently large $t$. Choose a nonzero rational solution and clear denominators. Its coefficients are not all zero in $A$ by the independence of the kept monomials.

The integer $P(x,Y)$ is nonzero eventually. Its resultant with $T^q-D$ in the variable $T$ is nonzero in $K$ by irreducibility, so the resultant is eventually nonzero on evaluation. Since $\log Y/H_0\to R_s/q$ for positive $Y$ (use $|Y|$ for either sign), we get
$$
                       \limsup\log|P(x,Y)|/H_0\le B.
$$

The monomial support gives $v_p(P(x,Y))\ge\lfloor t m_p\rfloor$ at all $p\le a$. When $Y\equiv v\bmod p$, omit finitely many fixed primes and truncate the indicated series in total degrees below $\lceil U\rceil$. Its $q$-th power agrees with $D$ up to terms of weight at least $U$. Hence the truncated root agrees with $Y$ modulo $p^{\lfloor U m_p\rfloor}$ by factoring the difference of $q$-th powers, the other factor being a unit. All the low components of the substituted polynomial vanish on evaluation eventually because they belong to $I$ and there are only finitely many of them. The rest have weight at least $U$. Consequently $v_p(P(x,Y))\ge\lfloor U m_p\rfloor$ at these primes. This gives
$$
           \liminf\log|P(x,Y)|/H_0\ge t+(U-t)\delta>B,
$$
a contradiction. This proves (3).

## 4. Exponents and the remaining two cases

Suppose there are infinitely many tuples in the theorem. Then $a\to\infty$ on a subsequence, since a bounded $a$ bounds all the indices and $2^k\le y^k$. First assume some fixed odd prime $q$ divides the exponents infinitely often and put $Y=y^{k/q}$. Every order of a prime divisor of $c$ persists in the sum for all large $a$, so $c=v^q$ with $v$ a fixed positive integer. For $p\le a$ outside a fixed finite set and $p\not\equiv1\bmod q$, the $q$-th root of $c$ modulo $p$ is unique. The weight in (3) is at least $(q-2)/(q-1)+o(1)>1/q$ by (1), a contradiction.

If $8\mid k$ infinitely often, put $Z=y^{k/8}$, $c=u^8$ as before and take $Y=Z^4$, $q=2$, $v=u^4$. For every odd prime $p\le a$ outside the divisors of $u$ with $p\not\equiv1\bmod8$, the order of $Z/u$ divides 4. This forces weight at least $3/4+o(1)$ in (3), again a contradiction.

It remains to treat odd prime divisors $q\to\infty$. Persistence of any prime order in $c>1$ rules this out. For $c=1$ again let $Y=y^{k/q}$. Factoring $Y^q-1$ at 2 gives $v_2(Y-1)\ge v_2(a!)$ since $Y$ is odd, so $\log Y\gg a$. Since $q\log Y=O_C(a\log a)$, $q=O_C(\log a)$. The [uniform progression estimate](TWO_TAIL_EXPONENTS.md#3-uniformity-over-primes) gives
$$
             \sum_{\substack{p\le a\\p\equiv1\bmod q}}\frac{\log p}{p}=o(\log a).
$$
At every other prime $p\le a$ except $q$ itself, $Y\equiv1\bmod p$ and $v_p(Y-1)=v_p(Y^q-1)\ge v_p(a!)$. The excluded primes cost $o(H_0)$ by Legendre's formula. Thus $\log(Y-1)\ge(1-o(1))H_0$ while $\log Y/H_0\to0$. Since every $k\ge2$ other than 2 and 4 either has an odd prime divisor or is divisible by 8, the theorem follows.

**Necessary conditions for the exceptions.** Give each prime $p\le a$ weight $(\log p)/(p\log a)$. By (1) and the uniform replacement these weights may be used in (3), and they sum to $1+o(1)$.

* In any unbounded family of squares $Y^2=c+\sum_i x_i$, we have $c=u^2$ and the weights on $Y\equiv u$ and $Y\equiv-u$ modulo $p$ each tend to $1/2$. Apply (3) to both signs and use that they exhaust the primes outside $2u$.
* For fourth powers $Y^4=c+\sum_i x_i$, $c=u^4$, the two signs $Y\equiv\pm u$ have weight tending to $1/4$ **each**. Both are bounded above by (3) for $q=4$. Together they already contain the primes $p\equiv3\bmod4$ outside divisors of $u$, of weight tending to $1/2$. Hence the weight of primes $p\equiv1\bmod4$ with $Y^2\equiv-u^2\bmod p$ tends to $1/2$.

These are necessary distributions along a hypothetical unbounded sequence. They give neither existence nor a contradiction for squares. The proof permits any fixed number of comparable moving indices, with any additional fixed positive shift. The number of moving indices and the ratio bound are not uniform. The unrestricted questions of Erdős #1108 remain open.

The [spacing argument](SQUARE_SPACING.md) applies the branch estimate to a product of two radicals and bounds the number of completions sharing the same largest index.

## Checks

[ComparableTail.lean](../spectral/ComparableTail.lean) proves the strict dimension margin for every positive integer $l$ by continuity of two finite geometric sums. It also proves the divisibility implication for weighted monomial support with any finite number of variables. The growth law, subsequence arguments, irreducibility and asymptotic steps above remain on paper.

The command `python -B -S -O experiments/comparable_tail_controls.py` checks 364 reductions using the consecutive-factorial relation, 720 dimension margins in dimensions 1 through 40 and seven forced-branch counts. In the quotient by $XW-Z^2-XZ$, the kept monomials of total degree $d$ with no $XW$ factor number $2d+1$. The script verifies degree preservation and evaluation at three factorial triples.
