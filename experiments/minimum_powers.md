# Few least indices admit a perfect power

Consider sums $F=\sum_{i\in S}i!$ with $S$ a nonempty finite set of
distinct positive indices. Write $m=\min S$. The number of summands and
the largest index may vary without restriction.

**Proposition.** Let $E(X)$ count the integers $m\le X$ for which at
least one such sum is a perfect power of some integer exponent $k\ge2$.
For an absolute $c>0$ and all sufficiently large $X$,

$$
E(X) \ll X\exp\big(-c(\log X)^{1/100}\big).
$$

For **fixed** $k\ge2$, the count with that exponent is
$\ll_k X\exp(-c_k(\log X)^{1/5})$ with $c_k>0$.

These are estimates on the least index. Even a single permitted least
index could support infinitely many different perfect powers. In
particular the estimates leave the family $1!+n!$ untouched. The
[finite computation](minimum_windows.md) is independent of this proof.

## 1. Orders forced by the least index

Write $V_p(m)=v_p(m!)$ and $s_p(m)$ for the sum of the base-$p$ digits
of $m$. Legendre's formula gives $(p-1)V_p(m)=m-s_p(m)$.
All logarithms are natural. In the proof $m$ is uniform on
$\{1,\ldots,\lfloor X\rfloor\}$, and $L=\log X$.

For each sufficiently large prime $p$ take

$$
T_p=\{1,\ldots,\lfloor\log p\rfloor\}\setminus\{2\}.
$$

Call $p$ good if for all $t\in T_p$ and all choices $a_j\in\{0,1\}$
one has

$$
p\nmid D_t(a),\qquad
D_t(a)=1+\sum_{j=1}^{t-1}a_j\prod_{i=1}^j(i-t).
$$

For a good prime write $A_p$ for the event that $m\equiv-t\bmod p$
for some $t\in T_p$. On this event **every** possible sum of minimum
$m$ has order $V_p(m)$ at $p$. Indeed, in $F/m!$ all terms from
$(m+t)!$ on vanish modulo $p$ and the rest give one of the displayed
integers. This holds even if all the other selected indices are beyond
the window. Put $w_p=|T_p|/p$.

In any dyadic interval $[D,2D)$, the number of primes which are not
good is $o(D/\log D)$. Here $D_1=1$ and for $t\ge3$ we have
$D_t\equiv 1\bmod(t-1)$, so the tested integers are nonzero.
Also $|D_t|\le3(t-1)!$. For all primes in the interval taken together
there are $O(2^{\log(2D)})$ words. Each integer has at most
$O(\log\log D)$ prime divisors of size at least $D$, and $\log 2<1$.

If $F$ is a perfect power, some prime $\ell$ divides its exponent.
For this **same** $\ell$ one must have $\ell\mid V_p(m)$ whenever
$A_p$ holds for a good prime. We will exclude this for almost all $m$,
first for small $\ell$ and then for unbounded $\ell$.

## 2. Uniform estimate for a group of primes

For the all-exponents assertion set $U=L^{1/100}$ and allow
$2\le\ell\le L^{7/20}$. For the fixed-exponent assertion instead set
$U=L^{1/5}$ and fix one prime $\ell\mid k$. In both settings take
$s\le C U$ distinct primes $p_i\le e^{4U}$, for any fixed $C$.
Write $e(x)=\exp(2\pi i x)$ and let $a_i$ be integers, at least one
nonzero modulo $\ell$. Uniformly in the real number $\beta$,

$$
\left|\mathbb E_m e\left(\beta m+\sum_{i=1}^s
                  a_i V_{p_i}(m)/\ell\right)\right|
\le \exp(-L^\rho)
$$

for sufficiently large $X$. We may take $\rho=0.24$ in the first
setting and $\rho=0.48$ in the second. The unrestricted linear twist
will allow simultaneous conditions on $m$ itself.

### Digit calculation

Put $D=\exp(L/(3s))$. For each $p=p_i$ let $P=p^r$ be the first
power at least $D$. On the cyclic group of order $P$ consider the
function $f(x)=e(a_i V_p(x)/\ell)$ defined using representatives
$0\le x<P$. Use Fourier coefficients normalized by $1/P$.
Since $V_p(x)$ is the sum of the digits of $x$ weighted by
$u_j=(p^j-1)/(p-1)$, its phase separates over the digits.
Consequently

$$
\widehat f(b)=\prod_{j=0}^{r-1}
 \frac1p\sum_{d=0}^{p-1}e(d\theta_j),\qquad
 \theta_j=a_i u_j/\ell-bp^j/P.
$$

When $\ell\nmid a_i$, each adjacent pair has a phase at distance
at least $1/((p+1)\ell)$ from an integer, by
$\theta_{j+1}-p\theta_j=a_i/\ell$.
At that phase the corresponding factor has modulus
$\le1-c_0/\ell^2$ with an absolute $c_0>0$.
Indeed if $\delta=\|\theta_j\|\ge1/p$ the geometric sum gives
at most $1/(2p\delta)$. Otherwise expand one minus the squared modulus
as the average of $1-\cos(2\pi(d-d')\theta_j)$ over digit pairs.
A constant proportion have $p/4\le |d-d'|\le p/2$, giving a lower
bound $\gg p^2\delta^2$.

Using disjoint adjacent pairs for an active frequency yields
$\|\widehat f\|_\infty\le \exp(-c_1 r/\ell^2)$ for $r\ge2$.
For the periodic correlation
$C_i(h)=P^{-1}\sum_{x\bmod P}f(x+h)\overline{f(x)}$,
Parseval therefore gives

$$
\frac1P\sum_{h\bmod P}|C_i(h)|^2
   =\sum_b|\widehat f(b)|^4\le\exp(-2c_1 r/\ell^2).
$$

### Simultaneous shifts

Use $H=\lfloor D\exp(-L^\tau)\rfloor$ with $\tau=0.25$ or $0.50$,
respectively. For $1\le h<H$ the high base-$p_i$ digits of $m$
and $m+h$ agree except on a proportion at most
$h/P_i+O(h/X)$ of the integers, by counting the boundaries.
On the remaining integers the difference of the two valuations
uses only the low digits. The product of the periodic differences
averages over a full period $Q=\prod_i P_i$ to $\prod_i C_i(h)$
by the Chinese remainder theorem. Here $Q\le D^s e^{4sU}\le X^{1/2}$.

If $z_m$ denotes the phase in the proposed estimate, normalized
correlations $\mathbb E_m z_{m+h}\overline{z_m}$ thus have modulus
at most

$$
|C_i(h)|+O(sH/D+Q/X)
$$

for any one active $i$, since the twist contributes just $e(\beta h)$.
For this $i$ we have $r\gg L/(sU)$, so $r/\ell^2\gg L^{0.28}$
or $\gg_k L^{0.60}$, respectively. Averaging the modulus over the
shifts costs at most

$$
(P_i/H)^{1/2}\exp(-c_1 r/\ell^2)
$$

for the periodic term, by the full-period bound. Since
$P_i/H\le 2\exp(4U+L^\tau)$ this is $o(\exp(-L^\tau))$.
Finally replace the mean of $z_m$ by the mean of
$H^{-1}\sum_{h=1}^H z_{m+h}$ with error $O(H/X)$.
Cauchy–Schwarz and expansion of the square give the diagonal term
$1/H$, at most twice the averaged correlation bound, and $O(H/X)$
from shifted endpoints. Taking the square root proves the claim
with the specified $\rho$.

## 3. Removing small prime exponents

Use a set $\mathcal P$ of good primes in $[e^U,e^{4U}]$ with
$\mu=\sum_{p\in\mathcal P}w_p\asymp U$. The full set works by
Section 1 and the prime number theorem, by adding dyadic intervals.
Define $B_p=A_p\cap\{\ell\nmid V_p(m)\}$.

For any $s\le C U$ distinct primes from this set, the probability of
their $B_p$ intersection equals

$$
\prod_p \big(w_p(1-1/\ell)\big)+O(\exp(-L^\rho/2)).
$$

To see this expand the indicators of $m\bmod p$ and $V_p(m)\bmod\ell$
by finite Fourier inversion. The terms with all valuation frequencies
zero give the product above up to $O(\prod p/X)$ by ordinary residue
counting. All other terms are covered by Section 2. Each normalized coefficient has modulus at most one. The number of
Fourier terms and the number of subsets summed over below are each
$\exp(O_C(U^2))$. This is absorbed by the error since $U^2=o(L^\rho)$.

Apply the even Bonferroni upper bound to the event that none of the
$B_p$ occur, stopping at the first even integer $J\ge C U$. Increase
the fixed constant in Section 2 if needed. The corresponding independent
product is at most $e^{-\mu/2}$. The truncation error in the independent
model is at most $\mu^{J+1}/(J+1)!$, exponentially small in $U$ on
choosing $C$ large enough. Thus the probability is $\ll e^{-cU}$.
For fixed $k$ this proves the asserted bound. For variable $k$, summing
over all primes $\ell\le L^{7/20}$ still gives $\ll e^{-c' U}$.

We will also use the following version without valuation conditions.
For any such prime set and any specified nonnegative threshold
$h=o(U)$ the probability of fewer than $h$ hits $A_p$ is $\ll e^{-cU}$.
In fact, independently keep each hit with probability $1/2$. By the
same truncation, now using just the Chinese remainder theorem, the
probability that none are kept is $\mathbb E 2^{-R}\ll e^{-cU}$,
where $R$ counts the hits. Apply Markov's inequality to $2^{-R}$.

## 4. Choosing many compatible moduli for large exponents

Return to $U=L^{1/100}$. Put $y=L^{1/20}$.
For each prime $p$ write $p-1=d_p R_p$, where $d_p$ contains all
prime powers belonging to primes at most $y$ and $R_p$ contains the rest.

In the interval $[e^U,e^{2U}]$ restrict to good primes satisfying
$d_p\le L^{1/4}$. Denote this set by $\mathcal P_1$.
Its weight is still $\asymp U$. Indeed, for a full dyadic subinterval
$[D,2D)$, expand the sum of $\log d_p$ over the primes there.
For $q\le y$ prime, count $p\equiv1\bmod q^j$ with weight $\log q$.
For $q^j\le L^2$ the Brun–Titchmarsh inequality, applied up to $2D$,
bounds this count by

$$
(4+o(1))D/(\varphi(q^j)\log D).
$$

The larger powers together contribute
$O(D y\log y/L^2)$ by counting integers in the progression and summing
geometrically. Since
$\sum_{q\le y}\sum_{j\ge1}\log q/\varphi(q^j)=\log y+O(1)$
by the prime sum of Mertens (the $j\ge2$ correction is bounded),
the average of $\log d_p$ is at most $(0.20+o(1))\log L$.
Thus at least $1/5-o(1)$ of the primes in each such interval meet
the restriction. Discarding the exceptional primes from Section 1
costs $o(1)$ of the proportion.

Let $\mathcal P_2$ be all good primes in $[e^{3U},e^{4U}]$. It too
has weight $\asymp U$. Set $b=\lceil U/\log L\rceil$ and $r=100b$.
Outside an exceptional set of probability $\ll e^{-cU}$ there are
at least $103b$ hits in $\mathcal P_1$ and one in $\mathcal P_2$
by Section 3.

Join distinct primes $p,q$ in $\mathcal P_1$ if $pR_p$ and $qR_q$
share a prime divisor. The total edge weight $\sum w_p w_q$ is
$\ll U^4/y$. For a shared divisor of $R_p,R_q$, sum over all integers
$d>y$ dividing both $p-1$ and $q-1$. The weight of primes
$1\bmod d$ is $O(U^2/d)$ by comparison with the harmonic sum
over $1+jd$, $j\ge1$. Squaring and summing gives the bound.
For $p\mid q-1$ the contribution is at most
$O(U^3\sum_{n\ge e^U} n^{-2})$, and likewise with $p,q$ exchanged.

The probability that the hit primes contain $b$ pairwise vertex-disjoint
edges is at most

$$
2\left(O(U^4/y)\right)^b\ll e^{-cU}.
$$

Indeed for any such selection the joint probability is at most twice
the product of the vertex weights by residue counting, since the
product of the $2b$ distinct primes is $\le\exp(4Ub)=o(X)$.
Sum over ordered selections and drop the disjointness constraint
in the product of weights. Here $U^4/y=L^{-0.01}$.

In the complementary event remove the endpoints of a maximal matching.
There remain at least $r+1$ hit primes in $\mathcal P_1$ whose
$pR_p$ are pairwise coprime. For any given prime $\ell$ remove at
most one more prime to get $r$ such moduli all coprime to $\ell$.

## 5. The remaining prime exponents

First take $L^{7/20}<\ell\le e^{5U}$. Fix an ordered selection of
$r$ compatible primes from Section 4, with each $pR_p$ coprime to
$\ell$. We bound the probability of simultaneous hits with
$\ell\mid V_p(m)$ at all these primes.

Split the range of $m$ into blocks of length
$B=\lceil\exp(1000 U^2)\rceil$, extending the last block if necessary.
For each selected $p$ take $j$ least with $p^j\ge B$.
Then $j=O(U)$, and $\lfloor m/p^j\rfloor$ has at most two values
per block. Thus $s_p(m)$ belongs to the union of two integer intervals
of length $O(pU)$, from the fixed high digits and $j$ low digits.

By Legendre, $\ell\mid V_p(m)$ implies
$m\equiv s_p(m)\bmod \ell(p-1)$. Fix the residue of $m$ modulo
$\ell$. The possible digit sums with that residue number at most
$O(1+pU/\ell)$, so the fraction of permissible residues of $m$
modulo $R_p$ is at most

$$
\frac{O(1+pU/\ell)}{R_p}\ll L^{-0.09},
$$

using $R_p\ge(p-1)L^{-1/4}$ and $p\ge e^U$.
The hit condition also restricts $m\bmod p$ to a fraction $w_p$.
Since $\ell\prod pR_p\le\exp(5U+4Ur)\le B$ for large $X$, counting
modulo this product in the block costs at most a factor 2.
Summing over the residue modulo $\ell$ and over all blocks, the
probability for this selection is $\ll\prod_p (C_1 L^{-0.09}w_p)$.
Finally sum over all ordered selections and all these primes $\ell$.
The bound is

$$
\ll e^{5U}(C_2 U L^{-0.09})^r
  \le \exp((-3+o(1))U),
$$

since $r=100\lceil U/\log L\rceil$.

For $\ell>e^{5U}$ use one hit $p\in\mathcal P_1$ and one hit
$q\in\mathcal P_2$. Both digit sums are less than $e^{5U}$, and both
would be congruent to $m\bmod\ell$, so $s_p(m)=s_q(m)$.
In particular $s_q(m)\le (1+L)e^{2U}$. Each of the eight lowest
base-$q$ digits is at most this large. For a fixed $q$, counting
modulo $q^8=o(X)$ gives probability at most

$$
2\left(\frac{1+(1+L)e^{2U}}{q}\right)^8
  \le \exp((-8+o(1))U).
$$

There are at most $e^{4U}$ possible $q$. This bound handles all
larger $\ell$ together and completes the proof.

## Background and scope

* [Berend and Kolesnik, Journal of Number Theory 124 (2007)](https://doi.org/10.1016/j.jnt.2006.08.010)
  treat joint distribution of factorial orders with fixed primes and
  moduli. Section 2 gives the estimate used here with growing parameters
  and a linear twist.
* We use the prime number theorem, Mertens' estimate for
  $\sum_{p\le y}(\log p)/p$, and the
  [Montgomery–Vaughan form of Brun–Titchmarsh](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem).
* For comparison, [Pineda Montoya, Sections 3 and 7](https://hexagonmath.org/pdf/2612.02765)
  studies orders near the least index of sparse expansions and counts
  digit strings mapping into polynomial images. Here we count the
  projection onto possible minima, with arbitrary later terms.
* This is a research proof for review, without a Lean formalization.
  No effective numerical onset for the asymptotic estimates is asserted.
