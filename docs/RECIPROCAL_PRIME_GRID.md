# Reciprocal prime powers and factorial orders at several scales

**Analytic proof for review.** This note concerns prime selection and polynomial roots. Neither assertion uses a height conjecture. The [application to powerful sums](SCALE_HEIGHT.md) has a **separate geometric input**.

S. Pineda Montoya, [*Prime orders in sparse factorial expansions and gaps around sums of factorials*, Lemma 6.2](https://hexagonmath.org/pdf/2612.02765v1#page=15), gives a first-edge argument at primes above $\sqrt N$ for a term bound with coefficient $13/28$. We use simultaneous distribution of **all relevant reciprocal prime powers**, including when the prime is much smaller than $\sqrt N$. The method also gives a last edge and allows a positive lowest scale.

[The multiple row argument](LEGENDRE_HULL.md) extends this construction to the actual span and uses different targets at different powers of the same prime to control several edges simultaneously.

## 1. The edge statement

Fix $k\ge1$, $0\le\lambda_0<\cdots<\lambda_k=1$, and $0<\eta<1$. Consider a sequence of signed sums of distinct positive-index factorials with maximum $N\to\infty$. Suppose the indices partition into nonempty groups $C_0,\ldots,C_k$ with
$$
 \max_{m\in C_i}|m/N-\lambda_i|=o(1),\qquad
 \sum_i |C_i|\le (1-\eta)\frac{\log N}{\log\log N}.                  \tag{1}
$$
Write $a_i=\min C_i$, $B_i=\sum_{m\in C_i}\epsilon_m m!$ with $\epsilon_m=\pm1$. Fix **any** integers $0=e_0<e_1<\cdots<e_k$. For sufficiently large $N$ there is a prime $p>e_k$ at which all slopes from the rightmost point of
$$
                    (e_i,v_p(B_i)),\qquad 0\le i\le k,
$$
to the other points are pairwise different. If $\lambda_0=0$, one can also obtain pairwise distinct slopes from the leftmost point, possibly at another prime. Hence the number of simple roots over $\overline{\mathbb Q}$ of
$$
                         \sum_{i=0}^k B_i V^{e_i}
$$
is at least $e_k-e_{k-1}$, and at least $\max(e_1,e_k-e_{k-1})$ when $\lambda_0=0$. We do not add these two bounds.

We prove the claims by subsequence extraction. Given any counterexample sequence, it suffices to find the required primes on a further subsequence. Write $e(t)=\exp(2\pi i t)$ only in Section 2.

## 2. A prime exponential sum

Fix a positive integer $d$ and constants $0<\delta<B$. Uniformly for real coefficients $A_j$ such that
$$
 f(t)=\sum_{j=1}^d A_jt^{-j},\qquad
 X^\delta\le W=\max_j |A_j|X^{-j}\le X^B,
$$
we have, for some $\sigma>0$ depending only on the fixed parameters,
$$
             \sum_{X<p\le2X}(\log p)e(f(p))\ll X^{1-\sigma}.            \tag{2}
$$

### Integer sums

Here is the needed uniform estimate for intervals $I\subseteq[M,2M]$. For $M\ge X^{1/6}$, $M\le 2X$ and $g(t)=\sum_{j=1}^d b_j(t/M)^{-j}$ with $X^{\delta/2}\le W'=\max|b_j|\le X^{B+1}$,
$$
                          \sum_{m\in I}e(g(m))\ll M X^{-\rho}
$$
for a fixed $\rho>0$. Choose an integer $l\ge3$ with $l/6>B+2$. On $1\le u\le2$, the derivatives of orders $l,\ldots,l+d-1$ of $\sum b_j u^{-j}$ cannot all have size less than $c W'$ for a sufficiently small fixed $c>0$. Indeed the matrix of derivatives is invertible: after nonzero row and column scalings it evaluates the successive monic rising factorials of degrees $0,\ldots,d-1$ at $j+l$ for $1\le j\le d$. Its inverse is bounded on the compact interval. All these derivatives are $O(W')$.

Cut at the roots where any such derivative equals $\pm cW'/2$. Clearing powers of $u$ bounds the number of cuts solely in terms of $d,l$. On each piece some derivative of order $h$ has one sign and absolute size comparable to $W'M^{-h}$ in the original variable. Short pieces of length below $MX^{-\xi}$ are harmless, where $\xi>0$ is smaller than $1/12$ and $\delta/(4(l+d))$. On longer pieces use [Arias de Reyna, formula (1)](https://arxiv.org/pdf/2407.02094#page=1), negating the phase if needed. With interval length $Y$ and derivative size $\Lambda\asymp W'M^{-h}$, the quantities $1/Y$, $\Lambda$ and $1/(\Lambda Y^h)$ are all bounded by negative powers of $X$. That estimate gives the desired power saving, including subintervals obtained by intersecting with $I$.

### Passing to primes

Use Dirichlet convolution and write $\mu_{\le U}$ and $\Lambda_{\le V}$ for truncations of the Möbius and von Mangoldt functions, now with $U=V=X^{1/5}$. Vaughan's identity here is
$$
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
       -\mu_{\le U}*\Lambda_{\le V}*1+\mu_{>U}*\Lambda_{>V}*1 .
$$
It follows by expanding the last convolution using $\mu*1$ equal to the identity and $\Lambda*1=\log$. The first term has no support in the interval. In the next two, after fixing the short factor $m\le X^{2/5}$ the inner phase is $f(mt)$ on $X/m<t\le2X/m$, with normalized size $W$. Apply the integer estimate, using partial summation for a log weight. Coefficients of the short factors are bounded by $1+\log(2X)$ since $\sum_{h\mid m}\Lambda(h)=\log m$. Summing costs only logarithms.

In the last term group $\Lambda_{>V}*1$ as one variable. Divide both variables into dyadic ranges $m\asymp M,n\asymp R$ with $MR\asymp X$, $M,R\gg X^{1/5}$. Both coefficient sequences are bounded by $1+\log(2X)$. By Cauchy–Schwarz in $m$ the squared block sum is bounded, up to log powers, by
$$
 M\sum_{n_1,n_2}\left|\sum_{m\in I(n_1,n_2)}
             e(f(mn_1)-f(mn_2))\right|,
$$
where the product restrictions give intervals. Choose $0<\zeta<\min(1/10,\delta/4)$. The $O(R^2X^{-\zeta}+R)$ pairs with $|n_1-n_2|\le R X^{-\zeta}$ are estimated trivially. For the others the normalized coefficient maximum is comparable to $W |n_1-n_2|/R$ by the mean value theorem, so the integer estimate applies. This saves a fixed power after taking square roots and summing the blocks. Removing prime powers of exponent at least two costs $O(\sqrt X\log^2 X)$, proving (2).

## 3. Selecting the prime scale

Pass to a subsequence on which all the limits
$$
       \alpha(u)=\lim \frac{\log(1+|u\cdot a|)}{\log N},
       \qquad u\in\mathbb Z^{k+1},\quad a=(a_0,\ldots,a_k)
$$
exist. These numbers are in $[0,1]$. There are only finitely many distinct values: extend to rational vectors by clearing denominators, then $\alpha(u+v)\le\max(\alpha(u),\alpha(v))$ and nonzero rational scaling leaves $\alpha$ unchanged. Thus distinct values yield strictly nested subspaces $\{\alpha\le c\}$.

Let $L=\log N$. Choose $0<b<1/2$ and $\tau>0$ so small that
$$
                      1-2b>(1+\tau)(1-\eta).
$$
Consider $X=N^\theta$ with $b\le\theta\le1-b$. For a group $C_i$ put its indices in increasing order. For each gap $g$ between consecutive indices **within** any group, discard the parameters satisfying
$$
                         X/L^{1+\tau}\le g\le 3X .
$$
The measure removed is at most
$$
   \sum_g\frac{\log 3+(1+\tau)\log L}{L}
                       \le (1+\tau)(1-\eta)+o(1).
$$
Also require
$$
                    \sum_{g<X/L^{1+\tau}} g\le X/L^{1+\tau/2}.           \tag{3}
$$
Indeed each gap contributes at most $L^{-2-\tau}$ to the integral in $\theta$ of $g/X$ on the region where it is small. Summing over gaps and using Markov's inequality shows that the bad set for (3) has measure $o(1)$.

There remains a set of parameters of measure bounded below by a positive constant. Exclude sufficiently small fixed neighborhoods of the finitely many numbers $\alpha(u)/h$ for $1\le h\le\lceil1/b\rceil$. Choose a surviving $\theta=\theta_N$ and pass to a further subsequence with limit $\theta_*$. Then $d=\lfloor1/\theta_*\rfloor$ satisfies
$$
       X^d=o(N),\qquad N=o(X^{d+1}),
$$
since $\alpha((0,\ldots,0,1))=1$. For every fixed $u$ and $1\le h\le d$, $|u\cdot a|/X^h$ tends to zero or infinity with a power margin, determined by $\alpha(u)<h\theta_*$ or $\alpha(u)>h\theta_*$.

For each group take its initial segment through the first run of small gaps, starting with $a_i$. The signed factorial sum in this segment divided by $a_i!$ is a nonzero integer $D_i$. Nonvanishing follows from strict dominance, since the sum of all smaller positive-index factorials is less than the next factorial. Its logarithmic size is at most $\log N+L X/L^{1+\tau/2}=o(X)$ by (3). Every later term divided by $a_i!$ contains a multiple of every $p\in(X,2X]$, by the gap exceeding $3X$. Consequently, except for primes of total log weight $o(X)$ dividing some $D_i$, we have simultaneously
$$
             v_p(B_i)=v_p(a_i!)=\sum_{h=1}^d\lfloor a_i/p^h\rfloor.      \tag{4}
$$

## 4. Simultaneous floor patterns

Write $\mathbb T=\mathbb R/\mathbb Z$ and set
$$
  L_h=\{u\in\mathbb Z^{k+1}:\alpha(u)<h\theta_*\},\qquad
  T_h=\{z\in\mathbb T^{k+1}: u\cdot z=0\bmod1\ \text{for all }u\in L_h\}.
$$
As $p$ runs through $(X,2X]$ with weights $\log p/X$, the points
$$
                 (a/p,\ldots,a/p^d)\pmod1
$$
converge in distribution to the product of Haar probabilities on $T_1,\ldots,T_d$. In fact for a fixed character with rows $u_h$, if all $u_h\in L_h$ then the phases tend uniformly to zero, and the total weight tends to one by the prime number theorem. Otherwise the coefficient maximum in (2) for $A_h=u_h\cdot a$ is between fixed positive powers of $X$, giving limit zero for the Fourier coefficient. These are the Fourier coefficients of the stated measure: each $L_h$ is saturated and can be put in coordinate form by an integral basis change. Trigonometric polynomials are uniformly dense in the continuous functions on the ambient torus.

Every $T_h$ contains $t\lambda\bmod1$ for all real $t$ because $u\in L_h$ implies $u\cdot\lambda=0$. To address a zero coordinate $\lambda_0=0$, note that the projection of $T_h$ to this coordinate is either trivial or surjective, since $T_h$ is connected by saturation. In the trivial case $a_0/p^h=o(1)$ uniformly and is positive. Otherwise any neighborhood in $T_h$ of $t\lambda$ contains a relatively open set with its first coordinate in $(0,\epsilon)$, by a small displacement along a real tangent vector having nonzero such coordinate.

First choose $t>1$ so close to one that $t<2$ and $t\lambda_{k-1}<1$. Put $c_i=\lfloor t\lambda_i\rfloor$, so $c_i=0$ except $c_k=1$. For the **left** endpoint, if $\lambda_0=0$, take instead $-1<t<0$, giving $c_0=0$ and $c_i=-1$ for $i>0$. For every sufficiently small fixed $\epsilon>0$, in either construction there are primes of log weight $\gg_\epsilon X$ with integers $r_{hi}$ satisfying
$$
   |a_i/p^h-r_{hi}-t\lambda_i|<\epsilon,\qquad
   \lfloor a_i/p^h\rfloor=r_{hi}+c_i.                                \tag{5}
$$
Indeed all positive-scale coordinates of $t\lambda$ avoid integers. Take small open neighborhoods for these and use the preceding one-sided condition at a possible zero scale. For a trivial zero projection we leave that coordinate unrestricted in the open set and use the uniform estimate. Every resulting product neighborhood has positive limiting mass. We can impose (4) at the same time.

## 5. Separating the slopes

Let $b'$ denote the chosen endpoint index, $k$ or $0$. For distinct $i,j$ different from $b'$, consider the integral linear functional
$$
        U(z)=(e_j-e_{b'})(z_i-z_{b'})-(e_i-e_{b'})(z_j-z_{b'}).
$$
Slope equality is equivalent to $U(v)=0$ for $v=(v_p(B_i))_i$. If $|U(a)|/X$ tends to infinity, then
$$
                U(v)=U(a)\sum_{h=1}^d p^{-h}+O_{e,d}(1)\ne0
$$
by (4). Otherwise $|U(a)|/X\to0$, so $U(\lambda)=0$. Equation (5) gives $|U(r_h)|\le o(1)+4e_k\epsilon$ for every $h$. Choose $\epsilon<1/(10e_k)$ and use integrality to get $U(r_h)=0$. Hence $U(v)=dU(c)\ne0$, since the correction vector is a constant vector plus a unit at the chosen endpoint. The same prime works for all pairs.

The lower Newton polygon at the chosen endpoint now has one incident edge containing only its two endpoints. Its horizontal length is at least the adjacent abscissa gap. To see the simple-root claim directly, rescale the variable over a finite extension of $\mathbb Q_p$ by an element of valuation the negative edge slope. Scale the polynomial to minimum coefficient valuation zero. The reduction is a monomial times a binomial with two nonzero coefficients whose exponent difference is the horizontal length. The prime is greater than $e_k$, so the binomial has that many distinct nonzero simple roots over the residue field's algebraic closure. Hensel lifting gives as many simple roots in characteristic zero, which proves the assertion by invariance of multiplicities under field extension.

## A version without a bound on the number of later terms

The counting hypothesis (1) can be replaced by this condition for some fixed $b,\tau>0$ with $b<1/2$. For each sufficiently large $N$ a subset of $[b,1-b]$ of measure bounded below must have the following property. For $X=N^\theta$ at every parameter in that subset, each group begins with a nonempty prefix of width at most $X/(\log N)^{1+\tau}$, followed either by nothing or by a gap exceeding $3X$. Indeed Section 3 can start with this set, remove the same finite list of neighborhoods and use the specified prefixes directly. All later terms remain unrestricted within their groups. This includes groups with a single initial term followed by an arbitrary subset after a gap of size at least $N^\beta$ for any fixed $\beta>0$, subject to the same convergence to distinct scales.

## Verification scope

[EndpointGrid.lean](../spectral/EndpointGrid.lean) verifies the integral separation step in Section 5 and its conversion to slope cross products. For row $h$ take $q_h=p^h$, $F_h$ the slope determinant of the floors, $A=U(a)$, $C=U(c)$ and $M>4e_k$. The large case uses $dMp\le |A|$. In the small case (5) gives $|A|+|A-q_h(F_h-C)|<q_h$ for large $N$. Lean starts its row indexing at zero. The distribution of primes, selection of the scale and Hensel lifting remain on paper.

Run `python -B -S -O experiments/endpoint_grid_controls.py` to check 8,694 endpoint comparisons with up to nine prime-power rows, 24 large determinant examples and 5,512 signed prefix steps. The constructed examples check the arithmetic and do not test asymptotic equidistribution.
