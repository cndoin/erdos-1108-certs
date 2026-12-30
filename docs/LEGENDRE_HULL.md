# Using several Legendre rows to make all roots simple

**Paper proof for review.** We strengthen [the reciprocal prime argument](RECIPROCAL_PRIME_GRID.md) in two ways. We can handle the actual span even if every index divided by the maximum tends to one. With sufficiently many available prime-power rows, the same prime makes **every** lower edge have just two support points. This gives the full possible weight of primes of order one after applying the [separate external height input](SCALE_HEIGHT.md#height-input-and-verification-status).

## 1. Setup and estimates

Use signed factorial sums $F$ with $N\to\infty$, least index $m$, maximum index $N$, $W=N-m\gg N/\log N$. Write $H_*=\log(N!/m!)$ and $L=|F|/m!$. Suppose the positions $(i-m)/W$ converge as sets to
$$
                         0=\nu_0<\cdots<\nu_k=1 .
$$
Use nonempty groups with these limits, with minima $a_i$ and signed sums $B_i$. After extraction assume $m/N\to\alpha$. Define the increasing vector
$$
 \lambda_i=
 \begin{cases}
    \alpha+(1-\alpha)\nu_i&\alpha<1,\\
    \nu_i&\alpha=1 .
 \end{cases}
$$
For a positive integer $D$ assume, with fixed $0<\eta<1$, that the total term count is at most
$$
                     \frac{1-\eta}{D}\frac{\log N}{\log\log N}.          \tag{1}
$$
Alternatively assume the [prefix condition](RECIPROCAL_PRIME_GRID.md#a-version-without-a-bound-on-the-number-of-later-terms) with its positive-measure set inside $[b,1/D-b]$ for some $0<b<1/(2D)$. In this alternative the number of later terms can be arbitrary.

For **every fixed** $0=e_0<\cdots<e_k$ of integer exponents, the polynomial $\sum B_i V^{e_i}$ eventually has at least the following numbers of simple roots over $\overline{\mathbb Q}$.

* For $D=1$ we get $e_k-e_{k-1}$, and also $e_1$ if $\lambda_0=0$.
* For $D=2$ and $\lambda_0=0$ we get $\min(e_k,e_1+e_k-e_{k-1})$.
* For $D=\max(1,k-1)$ we get **all $e_k$ roots simple**, for every $\alpha$.

These conclusions use no height inequality. For example five positions require only three available rows for the full statement. Four positions need two and three positions need one. We make no assertion of optimality of this row count.

## 2. Realizing prescribed corrections

Use [Sections 2–4 of the prime estimate](RECIPROCAL_PRIME_GRID.md#2-a-prime-exponential-sum). We recall the details that change. As usual work by extracting from a proposed counterexample. Choose $\theta$ in $[b,1/D-b]$ with $b,\tau>0$ small so that
$$
              1/D-2b>(1+\tau)(1-\eta)/D.
$$
The same removed-measure bound leaves a positive-measure set. In the prefix alternative start directly from that set. Avoid the same finite list of transition neighborhoods, pass to a limiting $\theta_*$, and put $X=N^\theta$ and $d=\lfloor1/\theta_*\rfloor$. Then $d\ge D$. For every fixed integral linear form $U$ and $1\le h\le d$, $|U(a)|/X^h$ tends to zero or infinity with a power margin. The earlier distribution proof needs $a_k=N^{1+o(1)}$, which follows from $a_k=N-o(W)$.

In each row the limiting torus contains $t\lambda$ modulo one for every real $t$. For $\alpha<1$ this is the original limit argument. For $\alpha=1$, any character $u$ with $|u\cdot a|/X^h\to0$ satisfies $u\cdot a=o(W)$, by the power margin and $W\gg N/\log N$. First divide by $N$ to see $\sum u_i=0$, then subtract $m$ from each coordinate and divide by $W$ to get $u\cdot\nu=0$. This proves the new assertion.

Choose fixed $t_h$ independently for $1\le h\le d$, avoiding integral $t_h\lambda_i$ at every positive coordinate. The limiting product measure argument gives primes $p\in(X,2X]$ with
$$
 \left|a_i/p^h-r_{hi}-t_h\lambda_i\right|<\epsilon,\qquad
 \lfloor a_i/p^h\rfloor=r_{hi}+\lfloor t_h\lambda_i\rfloor,\qquad
 v_p(B_i)=\sum_{h=1}^d\lfloor a_i/p^h\rfloor
$$
for integers $r_{hi}$. At a zero coordinate use the same one-sided choice as in the earlier proof. Let $c_i=\sum_h\lfloor t_h\lambda_i\rfloor$. An unused row has $t_h=1/2$.

For three indices $i<j<l$ define
$$
           U(y)=(e_j-e_i)(y_l-y_i)-(e_l-e_i)(y_j-y_i).
$$
Write $v=(v_p(B_i))_i$. If $|U(a)|/X\to\infty$, $U(v)$ has the sign of $U(a)$ by the bounded floor errors. Otherwise $U(a)/X\to0$, $U(\lambda)=0$ and integrality gives $U(r_h)=0$ in every row for $\epsilon<1/(10e_k)$. Thus $U(v)=U(c)$ exactly.

Here is a convenient simultaneous model for these signs, including zero. Let $V_0$ be the intersection of the kernels of all the latter triple forms with $U(a)/X\to0$. Orthogonally project $a/X$ to $V_0$, giving $y$. The change is $o(1)$, since the finitely many defining forms tend to zero and their joint map has a bounded inverse on its image when restricted to $V_0^\perp$. Consequently
$$
                   \operatorname{sgn}U(v)=\operatorname{sgn}U(y+c)       \tag{2}
$$
for every triple simultaneously. This holds uniformly for the finite list of row patterns used below. The choices may be made on the model before selecting the prime. If necessary pass to a further subsequence where the chosen pattern is fixed. The lower hull and all ties are determined by these signs.

## 3. Two endpoints at the same prime

For $\lambda_0=0$ take $t_1>1$ just above one and $t_2=-1/2$, with any remaining rows unused. The total correction, up to an additive constant, is one on the two endpoints and zero elsewhere. If $k\ge2$, no triple containing an endpoint has $U(c)=0$. Indeed such a triple either has exactly one raised point, or has the two endpoints at equal height with its middle point strictly below them. Equation (2) gives no such collinearity in the actual orders either.

Both extreme lower edges therefore have just two support points. If different, their horizontal lengths add to at least $e_1+e_k-e_{k-1}$. If identical, that single edge has length $e_k$ and is counted once. For $k=1$ this is automatic. Lifting the binomial reductions as in [the earlier proof](RECIPROCAL_PRIME_GRID.md#5-separating-the-slopes) gives the claimed simple roots, since $p>e_k$ eventually and distinct lower edges give distinct root valuations. The one-row result follows by using either endpoint correction on its own, with the right endpoint always available.

## 4. Clearing every lower edge

We prove an elementary fact for arbitrary initial real heights $y_i$ at the abscissae $e_i$. We need at most $k-1$ rows for $k\ge2$ to leave no lower supporting line through three points. Each row adds the vector $\lfloor t\lambda\rfloor$ coordinatewise.

First work with the strictly positive coordinates of $\lambda$, in order. Let $b_0$ be the index of the first such coordinate, either 0 or 1. Add one point at a time, maintaining that the processed lower hull has no edge with more than two support points. A new tie must involve the new rightmost point $i$ and a previous lower edge with endpoints $u<v<i$.

For each $i\ge b_0+2$ choose a fixed $s_i$ with
$$
        1/\lambda_i<s_i<\min(2/\lambda_i,1/\lambda_{i-1}),
$$
avoiding integers $s_i\lambda_j$ at all positive coordinates. The row $t=-s_i$ adds $-1$ to all earlier positive coordinates and $-2$ at $i$. Thus up to translation it lowers the new point by exactly one and leaves its predecessors fixed. Changes at later points are kept when they are processed.

Whenever there is a tie, apply this row. The old vertex $v$ now lies strictly above the chord from $u$ to $i$. Further lowering of $i$ preserves that inequality, and every later row in this stage translates all three points by the same amount. Hence $v$ can never again be on a lower edge. Repeat if another previous edge now ties. This process terminates and charges each row to a different removed point. The two extremes of the positive part are never charged.

If $b_0=0$, the cost is at most $k-1$ and we are done. If $b_0=1$, let $r$ be the number of vertices still present on the positive lower hull, including its extremes. The cost so far is at most $k-r$. Now insert point 0. A tie requires this point to be on the extension of one of the $r-1$ surviving edges. Each such line forbids just one height. The row $t=-1/2$ raises point 0 by one relative to the entire positive part. Among the $r$ possible shifts $0,\ldots,r-1$ one therefore works. The total cost is at most
$$
                            (k-r)+(r-1)=k-1.
$$
This includes a positive part with only one point. The row menu was finite and independent of $N$. Apply (2) and lift every lower edge. Their horizontal lengths sum to $e_k$, proving the full assertion.

## 5. Consequences with the external height input

Define the simple prime weight of $L$ by $S(L)=\sum_{v_p(L)=1}\log p$. Use the [transfer on the actual span](SMALL_RELATIVE_SPAN.md#2-transfer-of-the-height-argument), based on [Pineda Montoya, Sections 5 and 6](https://hexagonmath.org/pdf/2612.02765v1#page=11), and the [rounding of exponents](SCALE_HEIGHT.md#2-weight-carried-by-simple-factors). As $e_i/R\to\nu_i$, the preceding estimates give
$$
                          \liminf S(L)/H_*\ge \delta
$$
where $\delta$ is respectively $1-\nu_{k-1}$ (also $\nu_1$ when $\lambda_0=0$), $\min(1,\nu_1+1-\nu_{k-1})$ for the two-endpoint bound, and **1** for the full assertion. The rounding limit is taken after each fixed polynomial test. In the last case all factors in the generic Laurent factorization have multiplicity one, since their positive weights with multiplicities already sum to one.

When $W\log N/N\to\infty$, the same bounds hold with only primes above $N$ retained, as their complement costs $o(H_*)$. This rules out powerful $|F|$ in all these cases.

When $W\log N/N\to c\in(0,\infty)$ we have $\lambda_0=0$. For powerful $|F|$ all primes of order one in $L$ divide $m!$, so $1/2\le c\le1/\delta$ by [the lower span bound](SMALL_RELATIVE_SPAN.md#1-lower-bound-for-the-span) and $\vartheta(m)\sim N$. If $|F|$ is a fixed $q$-th power, they must have $v_p(m!)\equiv q-1\pmod q$, giving $c\delta\le\sigma_{q-1}$ in [the residue notation](SMALL_RELATIVE_SPAN.md#3-the-cost-of-multiplying-back-by-the-factorial). With the full bound the same residue identities force $q=2$ and $c=\log 2$. These power restrictions are relevant in particular to the prefix alternative. Under (1) itself the [band argument](ALL_POWER_BANDS.md) already excludes powers with $m\sim N$.

Consequently even without assuming a limit for $m/N$, a powerful sequence under (1) with $D=1$ and a finite limiting **rescaled** set must satisfy
$$
       \tfrac12-o(1)\le W\log N/N\le
                     1/\max(\nu_1,1-\nu_{k-1})+o(1).
$$
Indeed an unbounded subsequence of this ratio would admit a further subsequence tending to infinity with $m/N$ convergent. The one-row right endpoint bound would exclude it. All finite accumulation points then obey the critical-width bounds. The remaining cases include infinitely many limiting positions, general initial segments, and possible powerful sequences at critical width.

## Verification scope

Run `python -B -S -O experiments/legendre_hull_controls.py` for 119,844 exact lower hull tests. These check the row choices, permanent removal, final supporting lines and row budget. In 23 cases the construction uses the entire budget. The tests use rational scales and integer heights, including coincident heights and ties. The prime distribution, lifting, geometry and asymptotic conclusions are paper arguments.
