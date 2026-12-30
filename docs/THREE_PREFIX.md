# Three prime intervals for two positive initial positions

This sharpens [the thin group test](THIN_PREFIX.md) in both of its cases when $k=2$. We retain its assumptions, including the external height input and the small total width of the three initial groups. The later terms can occupy any positions from the cut onward. This is a paper argument with three integer lemmas checked in Lean.

## Result

Suppose either $|F|$ is a $q$-th power for fixed $q\ge2$, or $q=2$ and $|F|$ is powerful with $\nu_1,\nu_2$ rationally independent. If $q>2$ assume also $\nu_1\le1/(2q)$, with the other band discussed at the end. Then necessarily
$$
        \nu_1=\frac1{2q},\qquad
        \frac{2}{3q}<\nu_2\le\frac{3}{4q},\qquad
        \frac1q<v\le\frac32\nu_2\le\frac9{8q}.                        \tag{1}
$$
In both cases eventually
$$
        F=B_0\left(1+\frac{x_1+x_2}{q}
                    -\frac{q-1}{2q^2}x_1^2\right)^q,
              \qquad x_i=B_i/B_0 .                                    \tag{2}
$$

For squares this leaves only $\nu_1=1/4$, $1/3<\nu_2\le3/8$ and $1/2<v\le9/16$. In the mixed-order case (2) forces $F/B_0$ to be a rational square. Condition (1) and the identities are necessary. The [consecutive-divisor argument](TAIL_DIVISORS.md#4-exclusion-for-three-thin-initial-groups) excludes these possibilities when the bottom width is $o((\log N/\log\log N)^2)$.

## 1. Why there must be a mixed term

Let $r=\nu_2/\nu_1$, $t=1/(q\nu_1)$, $J=\lfloor t\rfloor$ and $b=v/\nu_1$. We have $J\ge2$ by assumption for higher powers and by [Section 4 of the thin group test](THIN_PREFIX.md#4-excluding-the-first-band-for-squares-and-powerful-sums) for $q=2$. With $X,Y$ representing $x_1,x_2$ put $S=R-1-X-Y$ as there. This is a fixed rational polynomial on the extraction. For every monomial $X^iY^j$ in $S$,
$$
                        i+rj>t,\qquad b>t .
$$
The [first interval](THIN_PREFIX.md#3-a-unique-minimum-unless-1-holds) gives
$$
                     1+t-J<r\le3/2.
$$
Moreover both $X^{J+1}$ and $X^{J-1}Y$ occur with nonzero coefficients. Indeed at the order pair $(1,2)$ the only possible tie with the pure term comes from that mixed term. We continue to use clean primes outside the fixed coefficient support.

## 2. Two further intervals

If $r\le4/3$, choose $p/N$ in a short fixed interval just above $\nu_1/3$. The order pair is $(2,3)$. Now
$$
              3i+4j>3J,\quad 2i+3j\le2J+1
                       \ \Longrightarrow\ (i,j)=(J-1,1).
$$
Thus $S(x)$ has order exactly $2J+1$, since this monomial occurs. But $3b>3J\ge2J+2$ makes the order of $C/B_0$ at least $2J+2$. This also excludes equality $r=4/3$.

For $4/3<r\le3/2$, choose $p/N$ just above $\nu_1/4$. The order pair is $(3,5)$, including at $r=3/2$ by the choice of side. Here
$$
             2i+3j>2J,\quad 3i+5j\le3J+2
                       \ \Longrightarrow\ (i,j)=(J-1,1).
$$
The order is exactly $3J+2$. If $J\ge3$ then $4b>4J\ge3J+3$ gives a contradiction.

We are left with $J=2$ and $4/3<r\le3/2$. Now take $p/N$ just above $\nu_2/4$. The pair is $(2,3)$ since $2<4/r<3$. From $2i+3j>4$ the only possible term of order at most five is $XY$, and it occurs. If $4b/r>6$ the factorial starting the tail requires order at least six. Therefore
$$
                              b\le3r/2.                                \tag{3}
$$
All intervals are taken sufficiently short and bounded away from their specified lower endpoint. Strict inequalities on target orders are used before taking floors.

## 3. Fixing the remaining weight

For $q$-th powers $t$ is a nonnegative integral combination of $1,r$. We have $2\le t<1+r<2r$, so $t=2$ is the only possibility.

In the mixed case use the product of ordinary polynomials with all multiplicities at least two from [the lattice argument](THIN_PREFIX.md#2-removing-the-extra-lattice-in-case-2). The unique term of greatest weight has exponent $(i,j)$ with
$$
                    i+rj=2t,\qquad i,j\in\{0,2,3,\ldots\}.
$$
Indeed each coordinate is a sum of nonnegative multiples of the factor multiplicities. Both coordinates cannot be positive since $2t<2+2r$. If $i=0$ then $j<3$ by (3) and $b>t$, so $t=r$ would follow, impossible. Hence $j=0$ and $4\le i=2t<2+2r\le5$. This gives $i=4,t=2$.

Every nonconstant normalized factor now has greatest term a positive power of $X$ since the total greatest exponent of $Y$ is zero. No multiplicity can be odd, as a sum of positive exponent contributions each at least two totaling four cannot include a three. Hence $R$ is a square. In both cases [the root truncation](PREFIX_POWERS.md#2-proof) applies. Its monomials through the cutoff are exactly $1,X,Y,X^2$, which proves (2). The positions follow from $t=2$, the interval for $r$ and (3).

## 4. Remaining band for higher powers

For $q>2$ and $\nu_1>1/(2q)$ the monoid condition instead gives $r=t$ since $1<r\le t<2$. Then $\nu_2=1/q$ and $R=(1+(X+Y)/q)^q$. At the first interval the orders are 1 and at least 2. Thus $S(x)$ has order exactly two and $b\le3/2$. In particular $2/(3q)<\nu_1$ and $v\le3\nu_1/2$. This does not exclude the band.

## Checks

[ThinPair.lean](../spectral/ThinPair.lean) proves the three integer implications for order pairs $(1,2),(2,3),(3,5)$, with unrestricted nonnegative exponents. The interval choices, polynomial reduction and asymptotic deductions are on paper.

Run `python -B -S -O experiments/three_prefix_controls.py` for 14,179 one-sided floor checks including the endpoints, 57 polynomial minimum tests and 2,730 surviving greatest-exponent checks in the mixed case.
