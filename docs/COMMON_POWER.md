# Counting after removing a forced divisor

**Paper proof for review.** The exact-power estimate is elementary.
The estimate for general $q$-full sums uses the
[truncated height input](HEIGHT_REPLAY.md). Two integer steps appear
in [CommonPower.lean](../spectral/CommonPower.lean).

## 1. Statement for fixed endpoints

Take positive binary factorial sums with minimum $m$ and maximum
$n\to\infty$, with no bound on the number of terms. Fix $q\ge2$.
Use the [least multipliers](NEXT_ORDER.md) for $q$-th powers and
$q$-full numbers, respectively. Write
$$
 X=n!,\qquad B=m!L(m!),\qquad U=\max(0,\log(X/B)).
$$
Both $B$ and $U$ depend on the rule chosen. The respective counts satisfy

* for $q$-th powers, at most
  $2^{\,U/(2q\log n)+o(U/\log n+\sqrt n)}$ words,
* for $q$-full numbers, at most
  $2^{\,U/(q\log n)+o((U+n)/\log n)}$ words.

The meaning of these upper bounds is that the positive excess of
$\log_2\max(1,\text{count})$ over the main exponent, divided by the
scale inside the corresponding little-oh, tends to zero.
In both cases $B>2X$ excludes every solution.

For example suppose $(n-m)\log n/n\to c$ with $0<c<\infty$.
In units of $n/\log n$, the upper exponents for powerful numbers and
squares are respectively
$$
               \frac{(c-1/2)_+}{2},\qquad
               \frac{(c-\log 2)_+}{4}
$$
up to $o(1)$. Strictly below each threshold there are eventually no
solutions of that kind. This follows from $\log(n!/m!)=(c+o(1))n$
and the limiting multipliers in [Section 3](NEXT_ORDER.md#3-the-threshold).
At equality or above, these counting results alone leave open
the existence of infinitely many solutions.

## 2. The reduction

For a prescribed common divisor $M$ of all the values one may use
$B=ML(M)$, in particular with $M=m!$. At each prime the order of
any admissible multiple of $M$ is at least its order in $B$.
Thus $B\mid F$. For $q$-full values even the product of the distinct
prime divisors outside $M$, raised to the $q$-th power, divides $F/B$.
For exact powers $B$ is itself a $q$-th power, so $F=Bz^q$
for an integer $z$. These are `common_completion` and `common_power`.

## 3. Uniform counting on the scale of the root

More generally, take **any** positive integer $B$, any integer
$q\ge2$, both allowed to vary with $n$, and put
$$
                   R=\frac{U}{q\log n}.
$$
Whenever $R/\sqrt n\to\infty$, the number of words of maximum $n$
of the form $Bz^q$ is at most $2^{(1/2+o(1))R}$. This also applies
without specifying the minimum. We give the changes needed to the
[many-row proof](COLUMN_SUMS.md).

Fix $0<\delta<1/4$. Use the low and exterior cutoffs
$$
      l=n-\lceil(1+\delta)R\rceil,\qquad
      v=n-\lceil(1/2+\delta)R\rceil.
$$
Here $R\le n/2$. For $0\le h\le n$ the uniform formula
$$
          \log(n!/(n-h)!)=h\log n+O(h^2/n)
$$
follows by summing $-\log(1-i/n)$ for $i<h$ when $h\le n/2$
and by the bound $n\log n-\log n!=O(n)$ otherwise. Thus
$$
            n^R l!/X=o(1),\qquad n^R(v!/X)^2=o(1).
$$
For $f(s)=(s/B)^{1/q}$ on $[X,2X]$,
$$
 f'(s)\asymp n^R/(qX),\qquad -f''(s)\asymp n^R/(qX^2)
$$
with absolute constants, since $1/2\le1-1/q<1$. Therefore the
spacing and integer sum arguments still apply. In particular the
ratio of the mixed contribution to $p_i!j_i!/X$ stays between
absolute positive constants for differing rows.

If the middle words number at least $2^{\epsilon R}$ for a fixed
exterior, apply Section 3 of the many-row proof with $R$ in place
of the length parameter $n$. The tree has $O(R)$ levels.
This yields any fixed required number of rows with leading positions
$p_i$ separated from each other and from $n$ by $\gg_\epsilon R$,
where the constant can depend on the number of rows. The lower row
indices $j$ and all $p_i$ are $n-O(R)$.

In a comparison of $p!j!$ with $p'!s!$ within a constant factor,
$p,p'$ being distinct leading positions or one of them $n$, we also
have $s=n-O(R)$. Indeed $\log(n!/s!)=O(R\log n)$ by comparison,
and $\log(n!/s!)\ge(n-s)(\log n-O(1))$ by the average log of the
last $n-s$ factors. After interchanging sides to have $p<p'$,
$$
                 j-s=p'-p+O((1+R^2/n)/\log n).
$$
There are $O(1+R^2/(n\log n))$ integer differences, all $\gg R$.
The log ratio for fixed difference $a=j-s$ increases by
$\log((j+1)/(j+1-a))\gg R/n$ per step. Thus both projections of
all comparable pairs together cost
$$
                   O(n/R+R/\log n)=o(R).
$$
This is where the hypothesis $R/\sqrt n\to\infty$ is used.
Freezing the indicated columns within each row and applying the
same cancellation and injectivity argument gives a contradiction.
Counting exteriors and letting $\delta\downarrow0$ proves the bound.

### The transition range

The same $2^{(1/2+o(1))R}$ estimate holds when
$R/\sqrt n\to r\in(0,\infty)$. We justify the change in the
freezing step, since the preceding bound $O(n/R)$ alone is too large.

Suppose the middle-word count is exponential on this scale and
extract the rows as before. Write $h_i=n-p_i$. Pass to a subsequence
so that $h_i/\sqrt n\to b_i$, with distinct positive $b_i$, and
$1-1/q\to\lambda\in[1/2,1]$. Use all the finitely many functions
$$
         c+\lambda\sum_{i\in I}\sigma_i\exp(b_i^2-b_i z),               \tag{4}
$$
where $I$ is any nonempty subset of the $k$ rows, $\sigma_i=\pm1$,
and $c$ is an integer with $|c|\le k$. Each is nonzero as a function
by linear independence of exponentials of distinct frequencies
(or successive comparison as $z\to+\infty$). Hence together they have
only finitely many zeros in $[0,5r+2]$. For each $i$ freeze every
variable column $j$ such that $(h_i+n-j)/\sqrt n$ lies within a fixed
small distance of any of these zeros. The distance is chosen after
the limits are fixed, small enough that the union costs fewer than
$\epsilon R/20$ positions eventually. This follows by counting
integers in a fixed finite union of intervals of length proportional
to $\sqrt n$. The heavy rows therefore still have the required size.

If two different tuples have equal column totals along a further
subsequence, the same exact equation $E+\sum_i Z_i=0$ holds.
Among differing rows put $a=\min_i(h_i+n-j_i)$, where $j_i$ is
the largest differing index inside row $i$. Extract so that the
nonempty set $I$ attaining the minimum is fixed and $a/\sqrt n\to z$
in the indicated compact interval. All relevant indices are
$n-O(\sqrt n)$. Uniformly for $t=O(\sqrt n)$,
$$
      (n-t)!/n!=n^{-t}\exp(t^2/(2n)+o(1))
$$
by summing $\log(1-i/n)$ to second order.
For every differing row the mixed term satisfies
$$
 Z_i=\pm(1-1/q)\frac{p_i!j_i!}{X}(1+O(1/n)).
$$
Indeed the leading digit in each difference has coefficient $\pm1$
and relative error $O(1/n)$, including along the entire segment from
Section 5 of the many-row proof. All arguments are $X(1+O(1/n))$,
so the same relative error holds in the derivative ratio, uniformly
in $q$. Fix the signs by extraction.

Divide the zero equation by $(n-a)!$. Terms with larger combined
deficit tend to zero because of at least one additional factor $1/n$
and bounded exponential corrections. Each term in $I$ tends to
$\sigma_i\lambda\exp(b_i^2-b_i z)$ since
$[h_i^2+(a-h_i)^2-a^2]/(2n)=h_i^2/n-h_i a/n$.
Thus $E/(n-a)!$ is bounded. The largest nonzero coefficient index
of $E$ cannot exceed $n-a$ for large $n$, by the factorial dominance
bound for bounded digits. Consequently this last ratio tends, after
extraction, to an integer $c$ with $|c|\le k$, allowing zero.
Equation (4) now vanishes at $z$, contrary to the frozen columns
for every $i\in I$. This proves injectivity in the transition range.

If $R=o(\sqrt n)$, fixing the top $\lceil 2R+2\rceil$ digits already
gives uniqueness by the first derivative estimate with $n^R$
replaced by an upper bound for $(X/B)^{1/q}$. This costs
$O(R+1)=o(\sqrt n)$ bits. The three cases, by subsequence extraction,
prove the first estimate of Section 1. The argument also works
uniformly for varying $q$ with error $o(R+\sqrt n)$ in the exponent.

## 4. Mixed prime orders

Here keep $q$ fixed and take $M=m!$. If $U=o(n)$, fixing
$\lceil 2(U+1)/\log n\rceil+2$ top digits leaves diameter less than
$B$ for large $n$, by the same falling product estimate. This gives
$o(n/\log n)$ bits. Otherwise it suffices by extraction to consider
$U\gg n$.

Set $Q=X/B$. The positive integers $F/B$ lie in $[Q,2Q]$.
Outside the set of primes through $n$, their radicals have log
weight at most $(U+\log 2)/q$. The excluded set has log weight
$O(n)=O(U)$. Fix $0<\delta<1-1/q$ and freeze the highest
$$
                  \left\lceil(1/q+\delta)U/\log n\right\rceil
$$
digits. The diameter of the remaining quotients is at most
$\exp((1-1/q-\delta/2)U)$ for large $n$. This follows by bounding
the remaining sum by twice its largest possible factorial divided by
$B$ and using the uniform falling product formula of Section 3.
The [cluster bound with common excluded primes](SUFFIX_SUPPORT.md#2-a-cluster-bound-with-shared-excluded-primes)
with $\rho=1/q+\delta/4$ leaves boundedly many values per fixed
exterior. Letting $\delta\downarrow0$ proves the second assertion.

[Finite controls](../experiments/common_power.py) check the forced
factors on 66150 inputs and test the scale comparisons on 1437
pairs of comparable factorial products. The real asymptotics,
transition argument and external height application are separate.
