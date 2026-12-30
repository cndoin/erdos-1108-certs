# Required indices at every polynomial scale above the minimum

**Analytic proof for review.** This result uses no height conjecture. It extends the range $[m^{3/4},m^{7/8}]$ in [the earlier argument, Theorem 3](COMPLETE_BOUNDARY_THEOREMS.md). We keep the prime crossing a cutoff, but use all powers of that prime in Legendre's formula.

## 1. Local obstruction

Fix $0<\epsilon<1/2$. There exists $c_\epsilon>0$ such that for all sufficiently large $m$, every integer
$$
                   m^\epsilon\le D\le m^{1-\epsilon}
$$
and every integer $q\ge2$ the following holds. Take any nonempty signed sum $F$ of distinct positive-index factorials with least index $m$. Either an index belongs to
$$
                          [m+c_\epsilon D,m+D)
$$
or
$$
             \sum_{\substack{p>D\\q\nmid v_p(F)}}\log p
                          \ge c_\epsilon D\log m .                       \tag{1}
$$
There is no restriction on the size or number of later indices. In particular a perfect power of any exponent at least two must meet every such band. The second alternative also obstructs values $|F|=b y^q$ if the prime support of the multiplier above $D$ has smaller log weight than the right hand side. It does not by itself exclude powerful numbers with mixed orders.

As an example, for a sum that is a perfect power with growing minimum $m$, the second index must be $m+m^{o(1)}$ in the sense that the **difference** from $m$ is $m^{o(1)}$. On any fixed range $0<\alpha<\beta<1$, at least $\gg_{\alpha,\beta}\log m$ of its indices must have offsets between $m^\alpha$ and $m^\beta$. For the latter assertion choose a geometric sequence of cutoffs with ratio greater than $2/c_\epsilon$ and discard the two ends if necessary.

## 2. The prime estimate

Uniformly in $D,q$ we claim
$$
  \sum_{\substack{p>D,\ \lfloor(m+D)/p\rfloor>\lfloor m/p\rfloor\\
                   q\nmid v_p(m!)}}\log p
                     \gg_\epsilon D\log m.                              \tag{2}
$$
Suppose otherwise. Choose a sequence with the ratio tending to zero. After extraction we have
$$
           \frac{\log D}{\log m}\to\theta\in[\epsilon,1-\epsilon],
        \qquad \frac{\log q}{\log m}\to\gamma\in[0,\infty].
$$
Let $d$ be the largest positive integer with $d\theta<1$. Choose a sufficiently small **fixed** $\rho>0$ and use disjoint dyadic ranges $(X,2X]$ with
$$
                         Dm^\rho\le X\le Dm^{2\rho}.                     \tag{3}
$$
We will obtain $\gg D$ log weight per range. The constants and $\rho$ may depend on the limiting exponents, since the assumed ratio tends to zero. This subsequence argument gives the uniform constant in (2).

For every sufficiently small $\rho$ the following bounds hold throughout (3) for large $m$:

* $X\ge m^{\epsilon/2}$, $2X<m$ and $m/X^d\ge m^\kappa$ for some $\kappa>0$ independent of further decreases in $\rho$.
* $X^{d+1}>m$, including when $(d+1)\theta=1$, since the dyadic ranges start above $D$ by the factor $m^\rho$. Thus $v_p(m!)=\sum_{h=1}^d\lfloor m/p^h\rfloor$.
* If $\gamma<1-\theta$ we also have $m/(qX)\ge m^\kappa$, decreasing $\kappa$ if needed. If $\gamma\ge1-\theta$ we have $m/(X-1)<q$, hence $0<v_p(m!)<q$.

Write $z_h=m/p^h$, $r=D/(4X)$ and $s=1/(100d)$. A continuous triangular tent of height one on an arc of length $b<1$ on the circle has integral $b/2$ and Fourier coefficients bounded by $O(\min(b,1/(b j^2)))$ at nonzero integer frequencies $j$, by convolution of two intervals. In particular its Fourier coefficients have bounded absolute sum and the tail beyond $K$ costs $O(1/(bK))$.

Let $\Phi$ be the product of tents on the fractional parts of $z_1,\ldots,z_d$, on the arc $(1-r,1)$ for $h=1$ and $(0,s)$ for each higher $h$. Nonzero weight ensures the prime crosses the required cutoff since $D/p\ge2r$. We have
$$
               \sum_{X<p\le2X}(\log p)\Phi
                    = (c_d+o(1))rX,\qquad c_d=2^{-d}s^{d-1}.            \tag{4}
$$
In the case $\gamma<1-\theta$ we also have, with $e(u)=\exp(2\pi i u)$,
$$
        \sum_{X<p\le2X}(\log p)\Phi\,
                 e\left(\frac{\sum_{h=1}^d z_h-1}{q}\right)=o(rX).      \tag{5}
$$

Here are uniform details. Truncate each tent at $K=\lceil m^{6\rho}\rceil$. The product error is $O_d(1/(rK))=o(r)$ since $r\ge m^{-2\rho}/4$. For (4) the zero frequency gives the main term by the prime number theorem. Every other frequency has phase $\sum j_h m/p^h$, with some nonzero $j_h$, so the normalized coefficient maximum is at least $m/X^d$. In (5) the first coefficient always has absolute value at least $m/q$ since $|j_1+1/q|\ge1/q$. This is why no loss depending on the number of residue classes modulo $q$ is needed. In both cases the maximum is between $m^\kappa$ and $m^2$ if $\rho$ is sufficiently small.

Apply the [prime exponential sum (2)](RECIPROCAL_PRIME_GRID.md#2-a-prime-exponential-sum) with a lower exponent $\kappa$ and upper exponent $5/\epsilon$ in terms of $X$. These parameters are fixed before the final choice of $\rho$. A saving $X^{-\sigma}$ thus applies to every frequency under consideration. The bounded absolute sum of the Fourier coefficients allows us to sum these errors, and we choose $2\rho<\epsilon\sigma/2$. This proves (4) and (5) uniformly over (3).

If $\gamma\ge1-\theta$ all primes counted by (4) qualify. Otherwise multiply the weights in (4) by
$$
                  1-\cos\left(2\pi\frac{\sum z_h-1}{q}\right).
$$
By (5) the new total is asymptotic to the old one. But if $q\mid v_p(m!)$ on the support of $\Phi$, the argument before multiplication by $2\pi$ differs from an integer by at most $(r+(d-1)s)/q$. For large $m$ the cosine weight $1-\cos$ is then less than $1/4$. It never exceeds two. Consequently primes not divisible in order by $q$ contribute $\gg_d rX\gg_d D$ log weight. Summing over $\gg\rho\log m$ disjoint ranges contradicts the chosen sequence. This proves (2).

## 3. Locking the prefix

For the cut at $m+D$ let $P$ be the signed sum over indices below the cut divided by $m!$, and $l$ the largest offset in that prefix. Dominance gives $P\ne0$. For each prime in (2), every term at or above the cut vanishes modulo $p$ after division by $m!$. If $p\nmid P$ we therefore have $v_p(F)=v_p(m!)$, which is not divisible by $q$. All other primes in (2) cost at most
$$
                   \log|P|\le l\log(m+D)+\log(D+1).
$$
Take a positive uniform lower constant $c$ in (2) and choose $c_\epsilon<\min(1/2,c/4)$. If the band in Section 1 is empty then $l<c_\epsilon D$, so the discarded cost leaves at least $c_\epsilon D\log m$ for all large $m$. This proves (1).

## Verification scope

[PowerBands.lean](../spectral/PowerBands.lean) proves the exact crossing-prime test and the product bound for positive sums. For any finite set $T$ of primes crossing the cut whose initial orders are not divisible by $q$, if the sum is $b y^q$ with $b>0$, then
$$
                    \prod_{p\in T}p\le b\,|S_{<m+D}|(m+l)^l
$$
when the prefix ends at or before $m+l$ with $l<D$. No analytic estimate is assumed for this finite statement. The prime estimate (2) and the asymptotic conclusions are paper arguments.

Run `python -B -S -O experiments/power_band_controls.py` for 54,000 signed band tests including 3,000 strict exclusions, and 14,256 trinomial tests for the [three-scale argument](SCALE_VERTICES.md#3-three-limiting-scales).
