# Two narrow initial groups with an unrestricted tail

**Paper proof for review.** We use the [external sharp higher abc input](MULTIPLE_GAPS.md#2-the-higher-abc-input) and the [external truncated height inequality](SCALE_HEIGHT.md#height-input-and-verification-status) on curves. The number and positions of the later terms are unrestricted above the indicated cut.

## 1. Statements

Let $F=A+B+C$ be a signed sum of distinct positive-index factorials with minimum $m$, maximum $N\to\infty$ and $W=N-m$, where $W\log N/N\to\infty$. The three nonempty groups are in increasing order. Suppose the positions $(i-m)/W$ within $A$ tend uniformly to zero, those in $B$ tend uniformly to $y>0$, and the least position within $C$ tends to $v$ with $y<v\le1$. No convergence of the rest of the tail is required.

* For a fixed integer $q\ge2$, suppose $|F|$ is a $q$-th power and $v>1/q$. Then $y=1/(qJ)$ for some positive integer $J$, $v\le(J+1)y$ and eventually
$$
             F=A\left(\sum_{j=0}^{J}
                         \binom{1/q}{j}(B/A)^j\right)^q .               \tag{1}
$$
In particular $|A|$ is itself a $q$-th power. For positive sums and odd $q$, $J$ must be odd. For squares with $J=1$, (1) gives $B^2=4AC$ even if the last group has infinitely many limiting positions.

* For powerful $|F|$ suppose $v>1/2$. If additionally $m=o(N)$, then the widths $d_A,d_B$ of the first two groups must satisfy
$$
                     \liminf\frac{(d_A+d_B)\log N}{N}>0.                \tag{2}
$$
Thus a fixed initial sum, followed by one moving factorial at a positive scale and then **any** tail starting above $(1/2+\delta)N$ at a separated scale, gives only finitely many powerful absolute values for fixed positive margins. Both initial groups can even have arbitrarily many terms within widths $o(N/\log N)$.

Here a width is the difference of the largest and smallest indices within the group. The second assertion addresses powerful numbers of mixed prime orders. The proof will not assume that these are perfect powers.

## 2. From two cuts to a curve

Put $H=\log(N!/m!)\sim W\log N$, $x=B/A$ and $z=F/A$. Write $h$ for the absolute logarithmic height. By factorial dominance,
$$
  \log|x|\sim yH,\quad h(x)\sim yH,\quad
  \log|z|\sim H,\quad h(z)\sim H .
$$
Indeed the common denominator $|A|/m!$ has log size $o(H)$. The log weight of the primes in the numerator and denominator of $x$ is $o(H)$. The primes through $N$ cost $O(N)=o(H)$ and, after dividing each of $A,B$ by the factorial at its minimum, the remaining integers have log size $o(H)$ by the group widths.

Set $\tau=1/q$ in the power case and $\tau=1/2$ in the powerful case. Above $N$ all primes in $|F|/m!$ have order at least $1/\tau$, so
$$
                   \log\operatorname{rad}(|F|/m!)\le(\tau+o(1))H .
$$
The two cuts have combined length $v+o(1)$ on the normalized scale. As $v>\tau$, [the primitive gcd calculation](MULTIPLE_GAPS.md#3-cutting-at-the-chosen-gaps) with fixed $\epsilon<(v-\tau)/2$ forces the exceptional homogeneous equation $P(A,B,C)=0$. Thus $(x,z)$ satisfies a fixed nonzero polynomial equation, since
$$
                       P(1,X,Z-1-X)
$$
is nonzero by homogeneity and invertible affine substitution.

On any proposed sequence of exceptions pass to a subsequence on one irreducible curve over $\mathbb Q$, then lift to its smooth projective normalization $Y$. The varying heights give infinitely many distinct points and allow removal of any fixed finite set. In particular one may avoid the singularities. The curve is geometrically integral by density of the rational points on its smooth locus.

Let $D$ be the reduced divisor of zeros and poles of the nonconstant function $x$ on $Y$. The truncated counting function of $D$ is $o(H)$, since outside finitely many primes the extended map to the projective line takes reduction into $D$ to zero or infinity. Apply the height input with the ample bundle $x^*\mathcal O(1)$. We obtain
$$
                    h_{K_Y+D}\le \epsilon h(x)+o(H)
$$
for every fixed $\epsilon>0$. If $\deg(K_Y+D)>0$, a sufficiently large fixed multiple of this divisor minus $x^*\mathcal O(1)$ has positive degree, hence is ample on a curve and its height is bounded below. This contradicts the preceding bound for small $\epsilon$. Thus $2g(Y)-2+\deg D\le0$ by the [canonical degree formula](https://stacks.math.columbia.edu/tag/0C1A). There must be at least one zero and one pole. It follows that the genus is zero and there is exactly one geometric zero and one geometric pole, both rational. By the [characterization of the projective line](https://stacks.math.columbia.edu/tag/0C6U) choose a rational parameter $t$ putting these points at $0,\infty$.

Consequently for fixed $c\in\mathbb Q^\times$, an integer $s\ge1$ and a nonconstant rational function $R$,
$$
                         x=ct^s,\qquad z=R(t) .
$$
In what follows $t$ also denotes the parameter of a point on the sequence. Then $\log|t|\sim h(t)\sim yH/s$. Its reduced denominator has log size $o(H)$ and its numerator and denominator have joint log radical $o(H)$.

In fact $R$ is a polynomial. If $d$ is the degree of the rational map, $h(R(t))=d h(t)+O(1)$, by the height formula on the projective line. This also follows by evaluating coprime homogeneous defining forms at coprime integers. The common divisor is bounded by a fixed resultant and the maximum absolute value is comparable to the $d$-th power of the input maximum by compactness. Since $|t|\to\infty$, $\log |R(t)|$ equals the order of the pole at infinity times $\log|t|$ up to $O(1)$. Comparison forces pole order $d$. Therefore
$$
                         R\in\mathbb Q[T],\qquad y=s/d<1 .             \tag{3}
$$

## 3. What the factorial at the start of the tail forces

We detail a prime-order consequence of the same curve input. Let $U\in\mathbb Q[T]$ have $U(0)\ne0$. Factor it as a scalar times $\prod_i U_i^{e_i}$ with distinct primitive irreducible integral factors. For $t=a/b$ in lowest terms let $u_i=b^{\deg U_i}U_i(a/b)$. Then
$$
                   \log|u_i|=(\deg U_i)h(t)+O(1)
$$
since $|a|>|b|$ eventually and $|t|\to\infty$. On the projective line take the reduced divisor of $0,\infty$ and all distinct roots of $U$. Its log canonical degree is $\sum_i\deg U_i$. The truncated height inequality, with the coordinate primes costing $o(H)$, gives
$$
               \log\operatorname{rad}\left(\prod_i|u_i|\right)
                       \ge \sum_i\log|u_i|-o(H) .
$$
Thus primes occurring exactly once in the product account for all but $o(H)$ of its log size with multiplicity. Indeed the total order of primes with order at least two is at most twice the excess over the radical, in log weight. Removing primes through $N$, primes in $ab$ and any additional set of log weight $o(H)$ costs $o(H)$ more on the remaining simple primes. In particular the entire contribution of primes through $N$ with multiplicity in the numerator of $U(t)$ is $o(H)$, since the $e_i$ are fixed. The same conclusion holds trivially for constant $U$.

Now put $S(T)=R(T)-1-cT^s$, so $S(t)=C/A$ and $\deg S=d$. Write $S=T^\ell U$ with $U(0)\ne0$. If $a_C$ is the least index in $C$, the numerator of $C/A$ in lowest terms has log contribution at primes through $N$ at least
$$
               \log(a_C!/m!)-\log(|A|/m!)=(v+o(1))H .
$$
These orders can come only from $t^\ell$ up to $o(H)$. Since $h(t)\sim H/d$, we conclude
$$
                    \ell\ge vd>s,\qquad
                    R(T)=1+cT^s+O(T^\ell)\quad(T\to0).                 \tag{4}
$$

In particular $R(0)=1$. Apply the same prime-order argument to $R$, also excluding the support of $A$, whose log weight is $o(H)$. Every nonconstant irreducible factor contributes primes above $N$ with order in $F$ exactly its multiplicity. Hence in the power case every multiplicity is divisible by $q$. In the powerful case every multiplicity is at least two. This step is a one-variable instance of the prime-order transfer in [the scale argument](SCALE_HEIGHT.md#4-counting-primes-once).

## 4. The exact identity for powers

Write $R=Q^q$ with $Q\in\mathbb Q[T]$ and $Q(0)=1$, using (4) to normalize the factors. Its degree is $d/q$. As $\ell\ge vd>d/q$, the coefficients of $Q$ through its full degree equal those of $(1+cT^s)^{1/q}$ expanded at zero. Indeed two series of constant term one whose $q$-th powers agree modulo $T^\ell$ agree modulo $T^\ell$, by factoring the difference of powers in characteristic zero. Thus $s\mid d/q$ and, writing $d/q=sJ$,
$$
                     Q(T)=\sum_{j=0}^J \binom{1/q}{j} c^j T^{sj}.
$$
The first omitted coefficient is nonzero, so $\ell=(J+1)s$. Equations (3) and (4) give $y=1/(qJ)$ and $v\le(J+1)y$. Substitution gives (1). This conclusion holds eventually on the original sequence since $J$ is determined by $y,q$ and one can extract from any infinite sequence of violations. A positive rational with rational $q$-th root has an integral root if it is integral, so $|A|$ is a $q$-th power. For positive sums and odd $q$, the polynomial in $B/A$ must eventually be positive. Its leading sign is $(-1)^{J-1}$, giving the parity restriction.

The exceptional polynomial shape genuinely allows gaps. For example
$$
              (1+X/2-X^2/8)^2=1+X-X^3/8+X^4/64 .
$$
This example checks the algebra only. It gives no factorial representation.

## 5. Explicit width costs

Suppose $m=o(N)$. Write $a_B$ for the least index of $B$. Then $a_B\sim yN$, $a_C\sim vN$. The joint log size of $|A|/m!$ and $|B|/a_B!$ is at most $(d_A+d_B)\log N+2\log2$. Define
$$
           \Xi(y,v,L)=\sum_{h\ge1}
              \left[\min\left(\frac yh,\frac{v}{Lh+1}\right)
                            -\frac{y}{h+1}\right]_+ .
$$
This series converges by comparison with $\sum y/(h(h+1))$. Every partial sum is a certified lower bound for $\Xi$.

In the powerful case $v>1/2$, the left side of (2) is at least
$$
 \begin{cases}
  y\log2 & 1/y\notin\mathbb Z,\\
  \min(y\log2,v-y) & 1/y=2,\\
  \min\big(y\log2,\Xi(y,v,\lfloor d/2\rfloor+1)\big)
                & 1/y=d\in\mathbb Z,\ d\ge3 .
 \end{cases}                                                            \tag{5}
$$
For example $y=1/3$ and $v=3/4$ give the lower bound **$289/1260$**. Here $d=3$ and $L=\lfloor d/2\rfloor+1=2$. The terms of $\Xi$ for $h=1,2,3$ are $1/12,7/180,1/42$. For $h\ge4$ we have $y/h\le v/(2h+1)$, giving the telescoping tail $y/4=1/12$. Thus $\Xi=289/1260<56/243<(\log 2)/3$, using the first two terms of $2\operatorname{arctanh}(1/3)=\log 2$. All three bounds are strictly positive. In the third case $\lfloor d/2\rfloor+2\le d$ and $v>1/2$ make the $h=1$ summand positive.

To prove (5), extract on a subsequence realizing a finite liminf and apply Sections 2 and 3. For any fixed $h\ge1$ take primes in
$$
                        a_B/(h+1)<p\le a_B/h .
$$
Discard primes dividing the fixed nonzero rational coefficients in (3) and (4), including those of $U$, and call a remaining prime clean if it avoids the two normalized integers above. For large $N$ we have $p>m$, $p^2>N$. At every clean prime $v_p(A)=0$, $v_p(B/A)=h$.

If $s\ge2$, all clean primes require $s\mid h$ by $x=ct^s$. The other intervals must be covered by the normalized integers up to the fixed discarded primes. By the prime number theorem, summing first over finitely many disjoint intervals, the normalized width cost is at least
$$
           y\sum_{s\nmid h}\frac1{h(h+1)}
             \ge y\sum_{h\ \mathrm{odd}}\frac1{h(h+1)}
             =y\log 2 .
$$
Indeed the summands at the multiples of $s$ are at most the corresponding ones at the multiples of 2. This covers the first branch of (5) since $s=1$ requires $1/y=d$ integral.

Now let $s=1$. With $r_0$ the number of distinct roots of $R$, we claim
$$
                     \ell\le r_0+1\le\lfloor d/2\rfloor+1 .            \tag{6}
$$
The last inequality follows from powerfulness. For the first, $R'/R$ has reduced denominator of degree $r_0$ and numerator of degree at most $r_0-1$. Subtract $c/(1+cT)$. The difference is nonzero since $d\ge2$, and over the product denominator its numerator has degree at most $r_0$. By (4) it vanishes to order at least $\ell-1$ at zero, proving (6).

At a clean prime $v_p(t)=h$, so $v_p(C/A)=\ell h$ since $S(t)=t^\ell U(t)$ and $U(0)$ is a unit. Consequently, for $L=\lfloor d/2\rfloor+1$, the portion
$$
                      p\le a_C/(Lh+1)
$$
of each interval contains no clean prime by factorial divisibility. The prime number theorem and finite summation followed by a supremum give the cost $\Xi(y,v,L)$. This proves the third branch. If $d=2$, $R$ has a double root, so $R=(1+cT/2)^2$, giving $B^2=4AC$. Every odd prime in $(a_B,a_C]$ must then divide $B/a_B!$. This costs at least $v-y$ in the limit and proves the second branch.

### Perfect powers with a lower cut

For the $q$-th power case of Section 1, still with $m=o(N)$, (1) gives the width cost
$$
                   \liminf\frac{(d_A+d_B)\log N}{N}
                          \ge \Xi(y,v,J+1).                            \tag{7}
$$
Indeed $C/A$ is a fixed polynomial in $B/A$ vanishing to exact order $J+1$ at zero. Exclude the finitely many coefficient primes and apply the same interval argument. This bound is positive when $2v>(J+2)y$, in particular for **all $J\ge2$** since $v>1/q=Jy$. Therefore if both widths are $o(N/\log N)$, only
$$
          J=1,\qquad y=1/q,\qquad 1/q<v\le3/(2q),\qquad
          F=A(1+B/(qA))^q
$$
can remain. For $q=2$ this is already excluded by (5).

The argument leaves the threshold $v=\tau$ open. It also leaves sums without these two separated initial groups and general wider groups. The external inequalities and the deductions in this note have distinct verification scopes. See [the external replay](HEIGHT_REPLAY.md).

## 6. Verification scope

Run `python -B -S -O experiments/two_prefix_curve_controls.py` for 143 exact truncated binomial expansions, 420 valuation tests, 20,500 width comparisons, 14,925 signed tail divisibilities and 4,252 endpoint checks. The example after (5) is checked with exact fractions, including the point where the tail begins to telescope. The controls do not verify the geometric and asymptotic steps.
