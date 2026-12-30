# Two completions of the same lower factorial digits

The [Lean separation theorem](../spectral/CompletionGap.lean) compares two values, even when neither is a prefix of the other. For every fixed number of terms it gives a uniform bound on the number of 3-full extensions of **each** prefix by one more factorial. A 3-full integer has every prime divisor to order at least three. This condition need not make it a perfect power.

## Separation

Take $2000\le N$, $m<b\le n\le N$ and two integers $0<U<V\le2N!$ with
$$
 U\equiv V\pmod{n!},\qquad U=P+T,\qquad
 0<P\le2N^m,\quad b!\mid T,\quad T\ge0.
$$
Take an integer $w\ge1$. At primes $p>N$ not dividing $w$, assume one of $U,V$ is 3-full and the other is powerful, using a single orientation for all these primes. Then
$$
 (b-m)\log N < 41N+29\log w+40(N-n)\log N. \tag{1}
$$

Thus if $U$ is powerful, $V$ is 3-full and the common residue has a sufficiently long gap, they must coincide. The precise equality statement **completion_unique** also covers $U>V$ by requiring $P\le\min(U,V)$, $P\equiv U\bmod b!$ and
$$
 (b-m)\log N\ge41N+40(N-n)\log N.
$$

For factorial sums, take two distinct completions using only indices at most $N$, agreeing on all digits below $n$. If $m$ is a common occupied index and the digits from $m+1$ up to $b-1$ are zero, take $P$ to be the sum through $m$. The bound $P\le2m!\le2N^m$ is automatic, as are the congruences. Equality of values also implies equality of the sets, since each positive-index factorial exceeds the sum of all smaller positive-index factorials.

## How the cost of the upper block enters

Put $X=V-U=n!D$ and $R=N^{N-n}$. Then $D\le2R$ and $V\le2RX$. All prime factors of $X$ divide $(N\#)D$ where $N\#$ is the primorial. Apply [supported_pair](../spectral/TruncatedShift.lean) to $X,U,V$, allowing exceptions at the primes of $wD$. It gives a positive integer $A$ with $X\mid AU$ and
$$
 0.092\log A<3.598N+2.592\log(wD)+82+\log R
 \le 3.598N+2.592\log w+84+3.592\log R.
$$
The last $\log R$ accounts for the ratio of $V$ to the difference $X$. As $b!\mid X$ and $b!\mid T$, we have $b!\mid AP$. Now
$$
 b\log N-N\le\log(b!)\le\log A+\log2+m\log N.
$$
This gives (1). The proof through (1), including the real constants and the equality case, is in Lean. The counting consequences below are paper deductions.

## Boundedly many 3-full extensions per prefix

Fix $r\ge2$ and $s=r-1$. Fix a prefix of $s$ distinct positive indices starting at $a$ and ending at $t$. Denote its sum by $H$. Consider **all** $x>t$ for which $H+x!$ is 3-full. There are $O_r(1)$ such $x$, uniformly in the prefix.

For two of them $x<y$, apply (1) to $U=H+x!$, $V=H+y!$, $n=x$, $N=y$, $w=1$. For $y\ge2000$, every consecutive gap from $a$ to $x$, including $x-t$, is eligible. Their sum gives
$$
 (x-a)\log y < s(41y+40(y-x)\log y).
$$
By [Brindza and Erdős, Theorem 1](https://doi.org/10.1017/S1446788700033255), $a$ is bounded in terms of $r$ for every prefix having such an extension. Thus, for sufficiently large $y$ in terms of $r$, $a/y+41s/\log y\le1/2$. Rearranging gives
$$
 \frac xy<1-\frac{1}{80s+2},\qquad
 \log(y/x)>\frac{1}{80s+2}.
$$
This comparison even allows one of the two sums to be merely powerful.

Every sufficiently large feasible index is in $(t,25t)$ by the [penultimate bound](../spectral/Cut.lean). The count of indices above both thresholds is therefore less than $1+(80s+2)\log25$. All smaller indices together contribute $O_r(1)$, as claimed. The thresholds only depend on $r$, with no bound on the number of prime factors or on a power-free part.

## Counting all 3-full sums

For fixed $r\ge2$ there are $O_r(X^{r-2})$ sets of $r$ positive indices at most $X$ with 3-full sum. The first index is bounded, there are at most $X^{r-2}$ choices of the rest of the prefix, and the result above bounds the last index count for each prefix.

For $r\ge3$ with minimum at least 2 the bound improves to $O_r(X^{r-3})$. In fact a prime $a/2<p\le a$ has order one in $a!$, so the second index must be below $2p\le2a$ in any powerful sum. Both first indices are then bounded in terms of $r$.

These estimates concern all 3-full values without fixing a square class. The [separate determinant estimates](TWO_INDEX_DETERMINANT.md) apply to different sets of values. In particular, 3-full numbers with a fixed term count are still not proved finite in general.
