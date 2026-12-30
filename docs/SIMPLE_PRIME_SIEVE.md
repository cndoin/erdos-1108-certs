# Simple prime factors of unrestricted binary factorial sums

**Status.** Research proof for review, without a Lean formalization or a priority claim.
No conjecture on prime tuples, heights, factorial residues or on Erdős #1108 is assumed.
The asymptotic argument here is independent of the finite square computations.

## Statement

Put $F=\sum_{j=1}^N \epsilon_j j!$ with independent uniform bits. Write
$p\parallel n$ for $p\mid n,\ p^2\nmid n$, so $p\parallel0$ is false.
Take any fixed finite set $D$ of $h\ge1$ distinct integers. For powers of two
$Y<Z$ with $2Z\le N$ and $Y$ sufficiently large in terms of $D$,

$$
\Pr(\text{no }p\parallel F+t\text{ for any }Y\le p<Z,\ t\in D)
=\left(\prod_{Y\le p<Z}(1-h/p)\right)
 \left(1+O_D(1/\log Y)\right). \tag{1}
$$

All $p,q,\ell$ indexing prime sums or products below are prime.
The relative error is uniform in $Z,N$. The same formula holds if
$p\parallel F+t$ is replaced by $p\mid F+t$.

In particular the number of subsets of $[1,N]$ for which **all**
$F+t$, $t\in D$, are positive powerful integers is

$$
\ll_D 2^N/(\log N)^h. \tag{2}
$$

For $D=\{0\}$ this bounds the unrestricted powerful subsets in #1108,
regardless of cardinality, minimum, or clustering. Even allowing an
arbitrary finite subset of indices above $N$ to be appended, at most
$O(2^N/\log N)$ initial words can extend to a powerful sum. Indeed the
tests in (1) are unchanged by adding a multiple of $(N+1)!$.
The number of possible prefixes may still grow without bound. In
particular (2) is not finiteness, and the asymptotic in (1) is **not**
an asymptotic for powerful values.

For (2) take $Y$ a sufficiently large fixed power of two and $Z$ the
largest power of two at most $N/2$. Mertens' estimate gives
$\prod_{Y\le p<Z}(1-h/p)\asymp_D(\log Y/\log Z)^h$.
We prove (1) below. The main issue is controlling primes very close to
one another: the new bits available between them can be very few.

## 1. Mixing in a long factorial interval

Let $X\le p\le 2X$ and let $I\subset[0,p-1]$ consist of at least
$X^{9/10}$ consecutive integers. Uniformly over residues $b$,

$$
\Pr\left(\sum_{j\in I}\epsilon_j j!\equiv b\bmod p\right)
 = 1/p+O(\exp(-cX^{1/10})). \tag{3}
$$

Here an index 0 is allowed just for this auxiliary lemma. Fix a nonzero
frequency $a\bmod p$. Let $x_j$ be the centered representative of
$a j!\bmod p$, and put $U=X^{3/5}$. Three consecutive representatives
$x,y,z$ satisfy

$$
xz-y^2-xy=kp
$$

for some integer $k$, by the two factorial recurrences. If all three
absolute values are at most $U$, there are $O(1+U^2/X)$ choices of $k$
and $O(U)$ choices of $y$. The integer $y^2+kp$ is nonzero since
$p\nmid y$. As $x\mid y^2+kp$, there are $X^{o(1)}$ possible signed
divisors $x$ by the elementary divisor bound. The pair $x,y$ determines
the first index $j$ uniquely by $j+1\equiv y/x\bmod p$.
Thus at most $X^{4/5+o(1)}$ triples are small. At least a fixed positive
fraction of the indices have $|x_j|>U$, since one index lies in at
most three triples. Consequently

$$
\sum_{j\in I}\|aj!/p\|^2 \gg X^{9/10} U^2/X^2=X^{1/10}.
$$

Here $\|u\|$ is distance to the nearest integer. Independence and
$|\cos(\pi u)|\le \exp(-2\|u\|^2)$ bound each nonconstant Fourier
coefficient of the sum by $\exp(-cX^{1/10})$. Inversion proves (3).
Translation or multiplication by a unit does not affect the bound.

## 2. Concentration when the interval is short

For nonzero residues $w_1,\ldots,w_L$ modulo an odd prime $q$ let
$R=\#\{(i,j):w_i=w_j\}$, including the diagonal. Then

$$
\sup_b\Pr\left(\sum_j\epsilon_j w_j=b\bmod q\right)
\le 1/q+O(R/L^{5/2}). \tag{4}
$$

Here are details of the Fourier level-set argument. Set
$E(a)=\sum_j\|aw_j/q\|^2$ and $B_s=\{a:E(a)\le s\}$. For $s=L/100$,
$B_s$ is proper: the mean of $E$ over frequencies is
$L(q^2-1)/(12q^2)>s$. On $B_s$ the real part of
$\sum_j e^{2\pi i a w_j/q}$ is at least $L-2\pi^2s>L/2$.
Orthogonality gives $|B_s|\le4qR/L^2$. For $0<t\le s$ and
$k=\lfloor\sqrt{s/t}\rfloor$, the triangle inequality gives
$kB_t\subset B_s$, where the left side is a sumset. By
[Cauchy–Davenport, Theorem 1.1](https://www.math.tau.ac.il/~nogaa/PDFS/anrf3.pdf),
$k(|B_t|-1)+1\le|B_s|$. Hence
$|B_t|-1\ll qR\sqrt{t}/L^{5/2}$. Fourier inversion bounds the
nonzero-frequency contribution by $q^{-1}\sum_{a\ne0}\exp(-2E(a))$.
Integrate $2e^{-2t}(|B_t|-1)$ from zero to infinity and divide by $q$;
the part above $s$ is $O(e^{-2s})=O(R/L^{5/2})$ since $R\ge L$.
This proves (4), including bounded $L$ after adjusting the constant.

For $1\le M< X$ and $X\le q<2X$ let $R_q(M)$ be the collision count for
the last $M$ factorials before $q$. By Wilson these weights, in reverse
order, are $(-1)^{j+1}/j!$ for $0\le j<M$. Distinct positions $i<j$
collide only if $q$ divides

$$
(i+1)(i+2)\cdots j-(-1)^{j-i}.
$$

This integer never vanishes: the only positive product equal to one
occurs for $(i,j)=(0,1)$ and the sign is then negative. For $j-i<K$
there are $O(K)$ possible prime divisors at least $X$ by size. Thus

$$
\sum_{X\le q<2X}(R_q(M)-M)\ll M^3. \tag{5}
$$

More generally partition the $M$ positions into successive blocks of at
most $K$ positions, $1\le K\le M$. For each residue apply Cauchy–Schwarz
to its multiplicities in these blocks. This bounds $R_q(M)$ by
$\lceil M/K\rceil$ times the sum of within-block counts. The number of
off-diagonal pairs in the blocks is $O(MK)$, giving

$$
\sum_{X\le q<2X}R_q(M)\ll M^2\left(\frac{X}{K\log X}+K\right). \tag{6}
$$

## 3. An upper bound for prime pairs

We use only the elementary estimate, for $1\le L\le X^{9/10}$,

$$
\#\{X\le p<q<2X:L\le q-p<2L\}\ll LX/(\log X)^2. \tag{7}
$$

For clarity, here is a Selberg upper-bound proof. Fix the displacement
$d$. Sieve integers $n\in[X,2X)$ by the forbidden classes $0,-d$ modulo
each odd prime $\ell\le z$, taking $R_0=X^{1/10}$ and $z=R_0^{1/10}$.
Write $\rho(\ell)$ for the number of classes, $g(\ell)=\rho(\ell)/\ell$
and $w(\ell)=g(\ell)/(1-g(\ell))$, extended multiplicatively to
squarefree products of these primes. Use the divisor-closed family
$\mathcal R$ of these products at most $R_0$, including 1. Put
$G=\sum_{r\in\mathcal R}w(r)$ and define

$$
\lambda_s g(s)=\sum_{r\in\mathcal R:s\mid r}
  \mu(r/s)\mu(r)w(r)/G.
$$

Then $\lambda_1=1$ and $|\lambda_s|\le w(s)/g(s)\le s$.
For each $n$ square the sum of $\lambda_s$ over $s\in\mathcal R$
dividing $n(n+d)$. This majorizes the indicator of a surviving integer.
The Chinese remainder theorem gives a bound
$X\sum_{s,t}\lambda_s\lambda_t g([s,t])+O(R_0^6)$,
where brackets denote lcm and the error uses $\rho([s,t])\le st$.
The quadratic form equals $1/G$: expand
$g([s,t])=g(s)g(t)\sum_{r\mid(s,t)}1/w(r)$ and use Möbius inversion.

At least half the mass of the full product $\prod_{\ell}(1+w(\ell))$
is retained in $G$ for large $X$. Under product weights the expected
logarithm of the product of selected primes is
$\sum_\ell g(\ell)\log\ell\le 2\log z+O(1)$, so apply Markov's
inequality at $\log R_0$. Mertens' estimates now give

$$
G\gg(\log X)^2\prod_{\ell\mid d,\ \ell>2}\frac{\ell-2}{\ell-1}.
$$

Indeed the unrestricted double-class factor is $(1-2/\ell)^{-1}$
and the loss for each odd prime dividing $d$ is $(\ell-2)/(\ell-1)$.
The reciprocal loss has bounded mean over $d<2L$: expand the product
of $1+1/(\ell-2)$ and use convergence of
$\prod_{\ell>2}(1+1/(\ell(\ell-2)))$. Summing proves (7).

The classical estimates needed here can also be obtained from
$\vartheta(x)\ll x$ by the central binomial coefficient bound, followed
by $\log(n!)=\sum_{p\le n}\lfloor n/p\rfloor\log p+O(n)$
(the higher prime powers contribute $O(n)$).
This gives $\sum_{p\le x}(\log p)/p=\log x+O(1)$ and by partial summation
$\sum_{p\le x}1/p=\log\log x+C+O(1/\log x)$.

## 4. Conditional probability in one dyadic block

Let $X$ range over powers of two from $Y$ through $Z/2$. Fix **any**
bits at indices below $X$ and keep the others independent and fair.
Use the interior primes
$\mathcal P_X=\{X+\lceil X^{9/10}\rceil\le p<2X\}$.
Let $E_p$ denote divisibility of at least one $F+t$ by $p$.
The $h$ target residues are distinct once $Y$ is large. The unused
indices $[X,p)$ and (3) give

$$
\Pr(E_p)=h/p+O_D(\exp(-c X^{1/10})).
$$

The event is determined by bits below $p$. We claim

$$
\sum_{\substack{p<q\\ p,q\in\mathcal P_X}}\Pr(E_p\cap E_q)
\ll_D 1/(\log X)^2. \tag{8}
$$

For $q-p\ge X^{9/10}$ condition on all bits below $p$. Apply (3) on
$[p,q)$ to get $O_D(1/q)$ for the second event. The total for these
pairs is $O_D((\sum_{X\le p<2X}1/p)^2)$.

Group the other gaps into dyadic ranges $L\le q-p<2L$. Conditional on
bits below $p$, (4) on $[p,q)$ bounds the probability of $E_q$ by

$$
O_D(1/X+R_q(2L)/L^{5/2}).
$$

Here $2L<X$ for sufficiently large $X$, and adding positions can only
increase the collision count. This bound multiplies
$\Pr(E_p)\ll_D 1/X$. All $1/X$ terms in the conditional estimates
together contribute $O_D(1/(\log X)^2)$.

For $L\le X^{12/25}$ the diagonal $2L$ in the collision count contributes
$O_D(1/(\sqrt L\log^2 X))$ per dyadic range by (7). The off-diagonal
contribution is $O_D(L^{3/2}/X)$ by (5), using at most $2L$ choices of
$p$ per $q$. Both sum to $O_D(1/(\log X)^2)$.

For $X^{12/25}<L\le X^{9/10}$ use (6) with $K=\lfloor X^{12/25}\rfloor$.
Again there are at most $2L$ choices per $q$, so the contribution per
range is
$$
\ll_D \sqrt L\left(\frac1{K\log X}+\frac KX\right)
\ll_D X^{-3/100}.
$$
This proves (8). In particular we never assume independence for nearby
prime divisibility events.

The first two Bonferroni bounds now imply, uniformly in the fixed bits,
$$
\Pr\left(\bigcap_{p\in\mathcal P_X} E_p^c\right)
=M_X(1+O_D(1/\log^2 X)),\qquad
M_X=\prod_{X\le p<2X}(1-h/p). \tag{9}
$$
Indeed the first-order terms of the product and the union estimate
agree up to $O_D(X^{-1/10})$ for the omitted boundary. Higher terms
of the product have total magnitude $O_D(1/\log^2 X)$.

## 5. Iteration and the cost of squares of primes

Each block's interior avoidance event is determined by the bits below
$2X$. Iterate (9) by conditioning in increasing order of $X$. For any
dyadic $Y\le U\le V\le Z$ the probability of avoiding all interior hits
in $[U,V)$, even after fixing arbitrary bits below $U$, equals
$$
M(U,V)(1+O_D(1/\log U)),\qquad
M(U,V)=\prod_{U\le p<V}(1-h/p),
$$
since $\sum_{j\ge0}(\log U+j\log 2)^{-2}\ll1/\log U$.

To include the omitted boundaries, consider a hit at a prime in
$[X,X+\lceil X^{9/10}\rceil)$ together with avoidance at every interior
prime. Unconditionally the chance of a boundary hit in this block is
$O_D(X^{-1/10})$ by (3) on $[1,p)$. That hit is determined below $2X$.
Keeping only the required interior avoidance from $2X$ on bounds the
cost by $O_D(X^{-1/10} M(2X,Z))$. Relative to $M(Y,Z)$ its sum over
dyadic $X$ is
$$
\ll_D \sum_X X^{-1/10}(\log(2X)/\log Y)^h\ll_D Y^{-1/10}.
$$
This proves (1) for ordinary divisibility.

Finally, for each $p\in[Y,Z)$ and $t\in D$,
$\Pr(p^2\mid F+t)\ll1/p^2$. The first division costs $O(1/p)$ by (3).
After exposing bits below $p$ with $p$ dividing the partial sum plus $t$,
divide by $p$ and use the fresh terms
$$
(p+j)!/p\equiv -j!\pmod p,\qquad 0\le j<p.
$$
All these bits exist since $2Z\le N$ and later terms vanish modulo $p^2$.
Thus (3) costs another $O(1/p)$.

On the event of no simple hits but some divisibility, take the largest
prime $p$ with a hit, say in $[X,2X)$. For some $t$ it must divide
$F+t$ at least twice. By a union bound the probability of such a double
hit in this block is $O_D(1/X)$, and the event is determined below $4X$.
All later interior hits from $\min(4X,Z)$ onward are forbidden.
As before, the total relative cost is at most
$$
O_D\left(\sum_X X^{-1}(\log(4X)/\log Y)^h\right)=O_D(1/Y).
$$
Together with ordinary divisibility avoidance as a lower bound, this
finishes (1).

## Checks and limitations

The companion [finite controls](../experiments/simple_prime_controls.py)
check the residue and moment identities on small instances. These tests
do not validate the asymptotic estimates by themselves. The count includes
the empty word when testing congruences; positivity is required in (2).
The probability is over words, not over all positive integers, nor over
a uniformly selected fixed number of summands. Avoiding simple factors
below a cutoff does not control simple factors above that cutoff.
