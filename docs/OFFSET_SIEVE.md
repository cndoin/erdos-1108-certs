# A stretched exponential bound for possible minima of perfect powers

**Unconditional analytic proof for review.** No height theorem or restriction on the last factorial enters the argument. Two finite reductions are [proved in Lean](../spectral/OffsetLock.lean). The estimates for correlations, moments and the final count are paper arguments.

The [per-word sieve](WORD_SIEVE.md) subsequently improves the
exponent $(\log X)^{1/3}$ to $\sqrt{\log X/\log\log X}$.

## 1. Statement

Let $E(X)$ count positive integers $m\le X$ for which some nonempty finite signed sum of distinct positive-index factorials, with least index $m$, has absolute value a perfect power of **any** integer exponent $q\ge2$. Then for some absolute $c>0$,
$$
                  E(X)\ll X\exp\big(-c(\log X)^{1/3}\big).             \tag{1}
$$
This includes the positive sums in Erdős #1108. It strengthens the [earlier logarithmic bound](COMPLETE_BOUNDARY_THEOREMS.md#density-one-exclusion-by-nearby-prime-multiples) for possible minima. The proof allows offsets beyond one and makes no improvement claim for the density of the gcd restricted to primes dividing $m+1$. It does not count solutions per minimum, and does not prove finiteness.

We work with uniform integer $m\in[X,2X)$. Use
$$
       L=\log X,\qquad Z=L^{1/3}/100,\qquad
       k=\lfloor Z/100\rfloor,\qquad \gamma=10^{-4}.
$$
All asymptotics below are as $X\to\infty$. In particular each fixed positive multiple of $Z$ tends to infinity.

## 2. Primes working for every choice of digits

After changing the overall sign, divide the sum by $m!$ and write
$$
 D=1+\sum_{j\ge1} b_j\prod_{t=1}^j(m+t),
                    \qquad b_j\in\{-1,0,1\},
$$
with finite support. For $h\ge3$ a prime $p\mid m+h$ gives
$$
 D\equiv E_h(b):=1+\sum_{j=1}^{h-1}b_j(-1)^j
                    \frac{(h-1)!}{(h-1-j)!}\pmod p .
$$
Every $E_h$ is $1\bmod (h-1)$, so is nonzero, and $|E_h|\le3(h-1)!$. For constants $0<a<b$ take primes in $(e^{aZ},e^{bZ}]$ and offsets $3\le h\le H=\lfloor aZ/2\rfloor$. Delete from the band every prime dividing **any** of these $E_h$, for any digit vector. This deletion is independent of $m$. Its reciprocal weight is at most
$$
 e^{-aZ}\sum_{h=3}^H 3^{h-1}\frac{\log(3(h-1)!)}{\log 2}=o(1),
$$
since $\log 3<2$. Call a remaining prime a hit if $p\mid m+h$ for one of these offsets. Each hit fixes $v_p(|m!D|)=v_p(m!)$ for all words starting at $m$. Consequently a power of exponent $q$ requires
$$
                        q\mid v_p(m!)\quad\text{at every hit}.           \tag{2}
$$
The finite modular step for a positive normalized integer is [offset_lock](../spectral/OffsetLock.lean). For a signed integer take absolute values after the nondivisibility test.

Let $\mathcal P$ denote the remaining primes in the band, $Y$ the number of hits and $\mu=\sum_{p\in\mathcal P}(H-2)/p$. By Mertens' prime reciprocal estimate,
$$
                       \mu=(a\log(b/a)/2+o(1))Z.                       \tag{3}
$$
As $H<p$, each hit consists of exactly $H-2$ classes. For any $j$ specified distinct primes the Chinese remainder theorem gives $(H-2)^j$ classes modulo their product. Counting integers on the interval therefore yields, for $j\le 2Z$,
$$
 \mathbb E\binom Yj =
       \sum_{\substack{J\subseteq\mathcal P\\|J|=j}}
             \prod_{p\in J}\frac{H-2}{p} + O(e^{-L/2}).                \tag{4}
$$
Indeed the total error is $O(X^{-1}(|\mathcal P|H)^j)$ and $\log((|\mathcal P|H)^{2Z})=O_b(Z^2)=o(L)$. The main term is at most $\mu^j/j!$. We use three fixed bands only.

## 3. A lower bound on the number of hits

In the main band $(a,b)=(1,2)$ we have $.34Z\le\mu\le.36Z$ eventually. In each of the two auxiliary bands $(\gamma,2\gamma)$ and $(3\gamma,4\gamma)$ the mean is a fixed positive multiple of $Z$ up to $o(Z)$ and is less than $.36Z$.

Here is a direct lower-tail estimate. Set $s=1/4$ and $d=2\lfloor Z/2\rfloor$. The even Taylor truncation of $(1-s)^Y$ is an upper bound, with error at most $\binom Y{d+1}s^{d+1}$, by Taylor's theorem including the case $Y\le d$. Apply (4) through $d$ and compare the truncated expression to independent indicators with probabilities $(H-2)/p$. Applying the same Taylor bound to that model gives
$$
 \mathbb E(1-s)^Y
  \le \prod_{p\in\mathcal P}(1-s(H-2)/p)
           +\frac{(s\mu)^{d+1}}{(d+1)!}+O((d+1)e^{-L/2})
  \le e^{-\mu/4}+O(e^{-Z}).
$$
In the last inequality $e s\mu/(d+1)\le .09e<e^{-1}$. Thus the probability of zero hits in either auxiliary band is $O(e^{-c_1 Z})$ for some $c_1>0$. In the main band, by Markov's inequality,
$$
                 \Pr(Y<Z/4)\le (4/3)^{Z/4}\mathbb E(3/4)^Y
                                      \ll e^{-.01Z}.                   \tag{5}
$$
These exceptional sets are removed just once for all exponents.

## 4. A simultaneous bound for the exponent

Take any hits $p,r$ from the first and second auxiliary bands respectively. Write $s_p(m)$ for the base-$p$ digit sum. By the units digit and a trivial digit count,
$$
 s_r(m)\ge r-\lfloor 3\gamma Z/2\rfloor,\qquad
 s_p(m)\ll e^{2\gamma Z} L,\qquad s_r(m)\ll e^{4\gamma Z} L.
$$
Indeed $m\equiv-h\bmod r$ with $0<h<r$. Hence $s_r(m)>s_p(m)$ for large $X$. By Legendre's identity $(p-1)v_p(m!)=m-s_p(m)$ and (2),
$$
                   q\mid s_r(m)-s_p(m),\qquad q\le e^{5\gamma Z}.       \tag{6}
$$
See [offset_exponent](../spectral/OffsetLock.lean). The separation of the two bands eliminates the case of equal digit sums. We can now sum over all integers $q$ in (6) without a primality condition.

## 5. The factorial moment for a prescribed exponent

In the main band let $Y_q$ count hits satisfying (2). For any $q\ge2$ choose
$$
        \theta=\lfloor q/2\rfloor/q,\qquad
        w(t)=\tfrac12+\tfrac14 e(\theta t)+\tfrac14 e(-\theta t),
            \qquad e(x)=\exp(2\pi\mathrm i x).
$$
This function is nonnegative and equals one on multiples of $q$. Crucially $1/3\le\theta\le1/2$ for **every** $q$.

Choose $k$ distinct main-band primes and specify one of the hit offsets for each. Conditional on this one progression modulo their product, the probability that (2) holds for all of them is at most the mean of $\prod_p w(v_p(m!))$. In its exponential expansion the constant choice has coefficient $2^{-k}$. Every other choice has at least one frequency of distance at least $1/3$ from the integers. Apply [joint cancellation, (1)](DIGIT_CORRELATIONS.md#1-uniform-statement) directly on this progression. The coefficients are nonnegative with sum one. Thus the conditional probability is at most $2^{-k}+e^{-10Z}$. This bound is uniform in the chosen primes, offsets and $q$. We average it over the hit progressions **before** summing over subsets of primes. In particular the cancellation error is multiplied by the probability of the hits.

By (4),
$$
       \mathbb E\binom{Y_q}{k}
        \le (2^{-k}+e^{-10Z})
                      \left(\mu^k/k!+O(e^{-L/2})\right).
$$
If all hits obey (2) and $Y\ge Z/4$, then $\binom{Y_q}{k}\ge(.24Z)^k/k!$. Using $\mu\le.36Z$ we get
$$
   \Pr(Y_q=Y,\ Y\ge Z/4)
       \le (3/4)^k+e^{-10Z}(3/2)^k+O(e^{-L/2})
       \ll e^{-.002Z}.
$$
There are at most $e^{5\gamma Z}=e^{.0005Z}$ possible exponents left by (6). Summing the last bound over them, then restoring the exceptions from Section 3, gives probability $O(e^{-c_2 Z})$ for some $c_2>0$. To pass to $m\le X$ use the trivial bound below $\sqrt X$ and sum dyadic intervals above that point. This proves (1).

## 6. Checks and limits

Run `python -B -S -O experiments/offset_sieve.py` for exact signed-digit, divisibility, digit-difference and sieve inequalities. The [correlation tests](../experiments/digit_correlations.py) exercise the separate carry and progression identities. The analytic proof uses no finite search cutoff and gives no useful numerical onset. It leaves an unbounded exceptional set in the estimate. It also uses the common exponent essentially, so does not yield (1) for general powerful sums.
