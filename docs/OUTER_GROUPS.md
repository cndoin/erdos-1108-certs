# Checking just the two outer groups for up to five scales

**Paper proof for review.** Use [the same external truncated height input](SCALE_HEIGHT.md#height-input-and-verification-status) and notation for signed factorial sums $F=\sum_{i=0}^k B_i$. Suppose there are $2\le k+1\le5$ distinct limiting scales $0\le\lambda_0<\cdots<\lambda_k=1$. The groups $C_i$ are nonempty and their indices divided by $N$ converge uniformly to $\lambda_i$. Let
$$
                         \delta=\min_{1\le i\le k}(\lambda_i-\lambda_{i-1}).
$$
Fix $0<\eta<1$. If
$$
                   |C_0|+|C_k|\le(1-\eta)\log N/\log\log N,             \tag{1}
$$
then
$$
                  \liminf\frac{\log P_{>N}(F)}{\log(N!)}\ge\delta .
$$
In particular powerful absolute values are eventually excluded. **The intermediate groups have no term limit.** The same holds if the [initial segment condition](RECIPROCAL_PRIME_GRID.md#a-version-without-a-bound-on-the-number-of-later-terms) is imposed just on the two outer groups instead of (1). A single limiting position is excluded from this statement.

The argument combines two elementary restrictions on the lower Newton polygon with the reciprocal-prime estimates. The first two sections below do not involve a geometric hypothesis.

## 1. Prescribing a difference of factorial orders

Under the hypotheses on the two outer groups alone, for every **fixed** $M\ge2$ there is, for all sufficiently large $N$, a prime $p>M$ with
$$
                      v_p(B_k)-v_p(B_0)\equiv1\pmod M.                  \tag{2}
$$
Work by contradiction on a subsequence. Apply [Sections 3 and 4 of the reciprocal prime proof](RECIPROCAL_PRIME_GRID.md#3-selecting-the-prime-scale) to those two groups, with indices of the minima $a_0,a_k$. The earlier prime weight bounds and gap choice are unchanged. In the distribution argument use the vector
$$
                        (a_0,a_k)/(M p^h)
$$
for each $1\le h\le d$. All character tests give the same limiting groups: the coefficients have been divided by a fixed $M$, preserving both power margins. In particular the $h$-th limit torus contains the line $t(\lambda_0,1)/M$ modulo one, and the product distribution permits different $t$ for different $h$.

Choose $1<t<2$ with $t\lambda_0<1$ for $h=1$, and $t=1/2$ for $h\ge2$. On neighborhoods of these points one gets
$$
 \lfloor a_0/p^h\rfloor\equiv0\pmod M,\qquad
 \lfloor a_k/p^h\rfloor\equiv [h=1]\pmod M .
$$
Indeed $\lfloor x\rfloor\bmod M=\lfloor M\{x/M\}\rfloor$. At $\lambda_0=0$ take neighborhoods approaching the first coordinate from above, or use $a_0/(Mp^h)=o(1)$ if that projection is trivial, exactly as in the original argument. We obtain primes of log weight $\gg X$, enough to avoid the exceptional divisors of the two normalized prefixes. Legendre's formula now gives (2).

## 2. A polynomial with at most five terms

Let $f(V)=\sum_{i=0}^k B_i V^{e_i}$ with nonzero integer coefficients and fixed integers $0=e_0<\cdots<e_k=n$. Set $g=\min_{i\ge1}(e_i-e_{i-1})$. Suppose $p>n$ and
$$
               v_p(B_k)-v_p(B_0)\equiv1\pmod{2n}.                     \tag{3}
$$
We claim that $f$ has at least $g$ simple roots over $\overline{\mathbb Q}$.

A lower edge containing just its endpoints gives as many simple roots as its horizontal length. This follows by rescaling and lifting the nonzero simple roots of the reduction as in [Section 5 of the prime-selection proof](RECIPROCAL_PRIME_GRID.md#5-separating-the-slopes). If there is just one edge, (3) gives coprime horizontal and vertical differences, so it contains no other lattice point. More generally there is nothing left to prove if **any** edge contains only two support points.

Otherwise every edge has at least three support points. Consecutive edges share one endpoint, so with at most five terms the only remaining possibility has exactly two edges with three terms each. The sum of their vertical differences is odd by (3). Take an edge with odd vertical difference and translate its left endpoint to the origin. The middle abscissa $a$ and right abscissa $b$ must have $b\ne2a$, since the midpoint would have nonintegral ordinate.

Over the algebraic closure of the residue field, rescaling for this edge and removing the initial monomial gives $u+vV^a+wV^b$ with $uvw\ne0$. A repeated nonzero root satisfies
$$
                  (b-a)vV^a=-bu,\qquad (b-a)wV^b=au .
$$
There are at most $h=\gcd(a,b)$ such roots, since the quotient of any two has both its $a$-th and $b$-th powers equal to one. Each is exactly double, as the Vandermonde matrix at $0,a,b$ is invertible modulo $p>b$. Thus at least $b-2h$ roots are simple. Both $a$ and $b-a$ are positive multiples of $h$, and they are unequal, so the larger is at least $2h$. Consequently
$$
                    b-2h\ge\min(a,b-a)\ge g.
$$
Lifting these roots proves the claim. The size restriction is relevant: with six support points, two edges can use three and four terms respectively, and the parity step alone need not work.

## 3. Applying the height inequality

Use the generic factorization of [the scale argument](SCALE_HEIGHT.md#2-weight-carried-by-simple-factors). For the rounded direction with parameter $R$ the exponents satisfy $e_i/R\to\lambda_i-\lambda_0$. For every sufficiently large **fixed** $R$, Section 1 with $M=2e_k$ yields (3) eventually. Section 2 then gives at least $\min_i(e_i-e_{i-1})$ simple roots. As in that argument only factors of multiplicity one can contribute. Divide by $R$ and let $R$ tend to infinity to get simple-factor weight at least $\delta$. The geometric transfer in Sections 3 and 4 of the same reference proves the asserted lower bound.

The distinction from the [vertex test](SCALE_VERTICES.md) is that the support can even lie on a single rational line with many intermediate points. The distinction from [the all-group edge bound](SCALE_HEIGHT.md) is the absence of restrictions on all intermediate groups at the cost of using the minimum gap.

## 4. A six-term obstruction to the method

Take $p=7$, $n=5$ and
$$
                       (1+V)^2(1+7^7 V)^3.
$$
All six coefficients are positive and their 7-adic orders from degree zero up are $0,0,0,7,14,21$. The rise is $21\equiv1\pmod{10}$, so (3) holds. Nevertheless the two roots have multiplicities two and three. This refutes the polynomial criterion for six terms. It is not a factorial-sum counterexample.

[OuterEdges.lean](../spectral/OuterEdges.lean) verifies the primitive chord, two-edge parity, root-count arithmetic and the vanishing derivative of a product of a square and a cube at any root. The Newton polygon and height arguments are on paper. Run `python -B -S -O experiments/outer_edge_controls.py` for 142,785 small polygons including 11 two-trinomial cases, and the six-term obstruction. The program counts simple roots of the edge reductions over the algebraic closure via polynomial gcds.
