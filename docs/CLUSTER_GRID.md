# Counting powerful sums by varying the low digits

**Paper proof for review using the [external truncated height inequality](SCALE_HEIGHT.md#height-input-and-verification-status).** This argument permits arbitrarily many summands and makes no assumption on the limiting positions. The exceptional-set step and the count from a fixed exceptional polynomial have [Lean proofs](../spectral/ClusterGrid.lean). The geometric application remains on paper.

## 1. Bounds for factorial sums

For a positive integer $n$ put $X=n!$ and
$$
 R_n(F)=\prod_{p>n,\ p\mid F}p.
$$
For each fixed $0\le\rho<1$, the number of nonempty subsets of $[1,n]$ with maximum $n$ whose factorial sum satisfies $R_n(F)\le X^\rho$ is at most
$$
                         2^{(\rho+o(1))n}.                              \tag{1}
$$
In particular, for any fixed $j\ge2$, the number among **all** subsets of $[1,N]$ with nonzero sum having order zero or at least $j$ at every $p>N$ is at most
$$
                         2^{(1/j+o(1))N}.                               \tag{2}
$$
This includes powerful numbers at $j=2$. If $0\le\theta<1$ and the product of primes above $N$ occurring exactly once is at most $(N!)^\theta$, the analogous bound is $2^{((1+\theta)/2+o(1))N}$. These are upper bounds, with no assertion that the exceptional families grow.

The [effective estimate](EXPONENTIAL_FULL.md) for large prime orders has a different proof and explicit constants. The [repeated-difference argument](REPEATED_DIFFERENCES.md) gives a stronger exponent for exact powers without using this height input.

## 2. A uniform bound inside one progression

Fix $0\le\rho<1$ and $0<\delta<1-\rho$. For $X>0$, a positive integer $M\le X$ and one residue class modulo $M$, let $\mathcal F$ be a set of integers in that class in $[X,2X]$. Put
$$
 g=\gcd(F,M)\quad(F\in\mathcal F),\qquad Q=X/g,\qquad b=M/g .
$$
The gcd is constant on the class. Suppose
$$
 \begin{split}
  \operatorname{diam}\mathcal F&\le M Q^{1-\rho-\delta},\\
  \operatorname{rad}(b)&\le Q^{\delta/4},\\
  \operatorname{rad}(F/g)&\le Q^\rho\qquad(F\in\mathcal F).
 \end{split}                                                            \tag{3}
$$
Then $|\mathcal F|\le C_{\rho,\delta}$, uniformly even as the shift, modulus and gcd vary. For $M=1$ this gives a bounded number of powerful integers in any interval of length $X^{1/2-\delta}$ in $[X,2X]$.

Choose $k\ge 2$ with $(k-1)\delta>\rho+\delta/4$. For every ordered $k$-tuple from the set, **allowing repetitions**, use
$$
              x=F_0/M,\qquad t_i=(F_i-F_0)/M,\quad 1\le i< k.
$$
Here $h(x)=\log Q+O(1)$ and $h(t_i)\le(1-\rho-\delta)\log Q$. Indeed the reduced denominator of $x$ is $b\le Q$ and the shifts are integers.

On $Y=(\mathbb P^1)^k$ with coordinates $x,t_1,\ldots,t_{k-1}$ use the reduced boundary
$$
        D=\{x=0\}+\{x=\infty\}+\sum_{i=1}^{k-1}\{x+t_i=0\},
$$
taking the closures of the graphs. This is a simple normal crossings divisor. At a finite $x$ every graph through the point has a finite $t_i$ with its own differential $dt_i$ in the equation. At $x=\infty$ a graph through the point has $t_i=\infty$ and local equation $1/x+1/t_i=0$. The extra coordinate equation for $x$ at either endpoint is independent of all these graph equations. Repeated numerical values of the $t_i$ do not merge their coordinate directions.

Each graph has bidegree $(1,1)$ in its indicated pair. The canonical degrees are all $-2$. Hence
$$
 h_{K_Y+D}=(k-1)h(x)-\sum_{i=1}^{k-1}h(t_i)+O(1).
$$
With the usual integral model, primes dividing $b$ can be charged once to its radical. At every other prime all coordinates are integral, and reduction into the boundary requires a zero among the $F_i/g$. This follows by multiplying $x+t_i$ by the unit $b$. Thus
$$
 N^{(1)}(D)\le \log\operatorname{rad}(b)+\sum_{i=0}^{k-1}\log\operatorname{rad}(F_i/g)+O(1).
$$
All constants here are uniform in the tuple and parameters. Use the ample bundle of multidegree $(1,\ldots,1)$, of height at most $k\log Q+O(1)$. By the [height input](HEIGHT_REPLAY.md), outside a fixed proper closed set we get
$$
        (k-1)(\rho+\delta)\log Q
         \le (k\rho+\delta/4+k\epsilon)\log Q+O(1).
$$
Take $\epsilon>0$ rational with $k\epsilon<(k-1)\delta-\rho-\delta/4$. Hence for $Q$ sufficiently large all tuples belong to the fixed exceptional set.

On the affine chart take a nonzero polynomial $P$ vanishing on that set. Substitution of the displayed formulas for $x,t_i$ gives a nonzero polynomial in $F_0,\ldots,F_{k-1}$, since the linear change is invertible for every $M>0$. Its degree is bounded by $\deg P$, independently of $M$. It vanishes on the full Cartesian power $\mathcal F^k$, so $|\mathcal F|\le\deg P$ by the one-variable root bound applied successively. This is [cluster_grid](../spectral/ClusterGrid.lean). For bounded $Q$ the first line of (3) bounds the number of progression steps directly. This proves the uniform assertion.

## 3. Counting words

Fix a small $0<\eta<1-\rho$. In (1) freeze the digits above $L=\lfloor(1-\rho-\eta)n\rfloor$. The remaining range has diameter at most $2L!\le X^{1-\rho-\eta/2}$ eventually by Stirling. Every sum lies in $[X,2X]$, and
$$
            \log\operatorname{rad}(F)\le \rho\log X+O(n)
                  \le (\rho+\eta/4)\log X
$$
eventually, by the Chebyshev bound on the primes through $n$. Apply (3) with $M=1$, $\rho$ there replaced by $\rho+\eta/4$, and $\delta=\eta/4$. Distinct words give distinct integers by factorial dominance. Each high-digit pattern therefore has a bounded number of completions, and there are at most $2^{n-L}$ patterns. See [cluster_words](../spectral/ClusterGrid.lean) for the finite count from the polynomial condition, and [digit_injective](../spectral/CompletionCount.lean) for injectivity. Let $\eta$ decrease to zero.

For (2) split by actual maximum $n$. Maxima below $N/j$ cost at most $2^{N/j}$. Above that threshold $\log(N!)=O_j(\log X)$ and $N=o(\log X)$ uniformly. We have $\log\operatorname{rad}(F)\le(\log X)/j+O(N)$ by separating primes through $N$. The preceding argument therefore works with $\rho=1/j$ and error $O(N)$ in place of $O(n)$. Summation over $n$ costs a factor at most $N$.

For the weighted assertion put $a=(1+\theta)/2$, discard $n<aN$ as before, and use
$$
 \log\operatorname{rad}(F)\le\tfrac12\log X+\tfrac{\theta}{2}\log(N!)+O(N).
$$
For fixed small $\eta>0$, freeze the digits above $L=\lfloor(n-\theta N)/2-\eta N\rfloor$, which is positive for $n\ge aN$ and $\eta<(1-\theta)/4$. For uniformity set $r_n=1/2+\theta\log(N!)/(2\log X)$. For large $N$ we have $\log(2L!)/\log X\le 1-r_n-\eta/2$ and $\log\operatorname{rad}(F)/\log X\le r_n+\eta/8$. Round $r_n+\eta/8$ up to a multiple of $\eta/8$. The resulting finite list of parameters in (3) works with $\delta=\eta/4$. Thus $n-L\le aN+\eta N+1$ suffices, proving the claim.

## 4. Finite checks

Run `python -B -S -O experiments/cluster_grid.py` for integer tests of the reduction at all primes in the support, including nontrivial common divisors, repeated coordinates and infinity charts. It also checks digit partitions by direct enumeration. The tests do not estimate the height theorem's exceptional degree or onset. No count in this note proves global finiteness.
