# Thin initial groups force a nearby second position

**Paper proof for review.** We apply the [finite cover argument](PREFIX_COVER.md), with its external height input, to a prefix whose total width is small even on the prime number theorem scale. The tail can be arbitrarily long.

Let $F=B_0+\cdots+B_k+C$ be a signed sum of distinct positive-index factorials as in [the graph lemma](PREFIX_GRAPH.md), with $m=o(N)$ and group widths $d_i$ satisfying
$$
                   \sum_{i=0}^k d_i=o(N/\log N).
$$
Write $a_i$ for the minimum index in $B_i$, $a_C$ for the minimum in the tail and $\nu_i,v$ for their limits divided by $N$. These are also the limits using the span normalization. Fix $q\ge2$ and assume
$$
             0=\nu_0<\nu_1<\cdots<\nu_k\le 1/q<v\le1.
$$
Use all the initial positions through $1/q$, incorporating any later groups into the tail. Set $t=1/(q\nu_1)$, $J=\lfloor t\rfloor$.

We treat two cases.

1. $|F|$ is a $q$-th power, with no independence assumption.
2. $q=2$ and $|F|$ is powerful, with $\nu_1,\ldots,\nu_k$ linearly independent over $\mathbb Q$.

In **either** case, if $J\ge2$ then some $j\ge2$ must satisfy
$$
                1+(t-J)<\frac{\nu_j}{\nu_1}\le\frac32 .               \tag{1}
$$
In particular $t-J<1/2$. For **squares** and for case 2, $J=1$ is also impossible. Thus in both square and mixed-order settings above, at least two positive initial positions are required and $\nu_1\le1/4$.

## 1. What the prime intervals see

Put $x_i=B_i/B_0$ and $D_i=B_i/a_i!$. The total $\sum\log|D_i|$ is $o(N)$. In any fixed positive-length interval of primes proportional to $N$, the prime number theorem therefore supplies primes avoiding all $D_i$ and any fixed list of coefficient primes. At these primes for large $N$,
$$
 \operatorname{ord}_p(x_i)=\lfloor a_i/p\rfloor,\qquad
 \operatorname{ord}_p(C/B_0)\ge\lfloor a_C/p\rfloor .
$$
This uses $p>m$ and $p^2>N$. We call such primes clean.

In case 1, [the exact formula](PREFIX_POWERS.md) gives a fixed rational polynomial
$$
        R=T^q,\qquad S=R-1-\sum X_i,\qquad S(x)=C/B_0 .
$$
All monomials in $S$ have weight strictly above $1/q$ for the weights $\nu_i$, by the defining truncation of $T$. The first pure power of $X_1$ in $S$ is $X_1^{J+1}$ with nonzero coefficient $-q\binom{1/q}{J+1}$, by setting all other variables to zero.

## 2. Removing the extra lattice in case 2

In case 2 extract generically and use the [Laurent description](PREFIX_COVER.md). Rational independence makes the small base constant, with field $\mathbb Q$ because of the dense rational points. A character upstairs has a positive power equal to a rational constant times a monomial in the $x_i$. Write its rational exponent vector relative to the $x_i$ as $b$. At every clean prime avoiding that constant, integrality of the order of the character gives
$$
                           \sum_i b_i\lfloor a_i/p\rfloor\in\mathbb Z .
$$
For $j=k,k-1,\ldots,1$ take primes with
$$
                       \max(a_{j-1},a_j/2)<p<a_j .
$$
The floor vector is zero before $j$ and one at $j$. Descending induction gives $b_j\in\mathbb Z$ for every $j$. Apply this to a fixed basis upstairs. The lattices coincide.

The [edge argument](PREFIX_CONE.md#2-proof-of-the-bound) shows that every support exponent of $R$ lies in the nonnegative rational cone of the $x_i$, and therefore has nonnegative integer coordinates in this basis. Thus $R$ is an ordinary polynomial over $\mathbb Q$. Its normalized factors also have nonnegative exponents, since each has constant term 1 and coordinate minima add in products. Each multiplicity is at least two. The support of $S=R-1-\sum X_i$ has weights at least $v>1/2$.

On setting every variable but $X_1$ to zero, the resulting polynomial $r$ begins with $1+X_1$ and every root has multiplicity at least two. Thus $r$ has degree $d\ge2$ with $d\le1/\nu_1$. Write $\ell$ for the first degree beyond one. The [logarithmic derivative calculation](TWO_PREFIX_CURVE.md#5-explicit-width-costs) gives
$$
                J<\ell\le\lfloor d/2\rfloor+1\le J+1 .
$$
Indeed $r'/r-1/(1+X_1)$ has a nonzero numerator of degree at most the number of distinct roots, and vanishes to order $\ell-1$. Hence the first pure power in $S$ is again $X_1^{J+1}$.

## 3. A unique minimum unless (1) holds

Let $r_i=\nu_i/\nu_1$, $b=v/\nu_1>t$, and choose clean primes in a sufficiently short fixed proportional interval just **above** $a_1/2$. More precisely take $p/N$ slightly larger than $\nu_1/2$, bounded away from this endpoint so all limiting floor values stabilize from the right. We get
$$
                h_i=\lfloor a_i/p\rfloor=\lceil2r_i\rceil-1 .
$$
Thus $h_1=1$. If $J\ge2$, then $2b>2J\ge J+2$, so we may require $\lfloor a_C/p\rfloor\ge J+2$.

For $i>1$ we have $h_i-r_i\ge1/2$, and this difference is at least one if $h_i\ge3$, since $r_i\le(h_i+1)/2$. Every monomial $X^n$ in $S$ satisfies $\sum n_i r_i>t$. Its order at $x$ is the integer $\sum n_i h_i\ge J+1$. The pure power of Section 1 or 2 attains $J+1$. It cannot be alone there since $\operatorname{ord}_p(S(x))\ge J+2$.

Any other monomial of order $J+1$ must have total difference
$$
                 \sum n_i(h_i-r_i)< J+1-t\le1 .
$$
Hence exactly one variable other than $X_1$ occurs, with exponent one and $h_j=2$. The monomial is $X_1^{J-1}X_j$. Its weight gives $J-1+r_j>t$ and its order gives $r_j\le3/2$. This proves (1).

## 4. Excluding the first band for squares and powerful sums

Take $q=2$ and $J=1$, so $\nu_1>1/4$. In case 1, $T=1+\sum X_i/2$. In case 2 the total degree of $R$ is at most three because all its monomials have weight at most 1. Thus $R=(1+\sum X_i/e)^e$ for $e=2$ or $3$, since all factors have multiplicity at least two and the linear part is $\sum X_i$.

For $e=2$ in either case, $S=(\sum X_i)^2/4$. At a clean prime strictly between $a_1$ and the next minimum ($a_2$ or $a_C$), $x_1$ is a unit and every later $x_i$ has positive order. This contradicts $\operatorname{ord}_p(C/B_0)>0$.

For $e=3$ in case 2, $\nu_k=1/3$ by the greatest weight of $R$. At the primes of Section 3 the unique term of order two in $S$ comes from $X_1^2/3$. But $2v/\nu_1>3$ so the tail has order at least three. This contradiction finishes the proof.

The restrictions allow clusters of close positive positions when $J\ge2$. They do not settle arbitrary signed sums, including those with infinitely many limiting positions below the cut.
