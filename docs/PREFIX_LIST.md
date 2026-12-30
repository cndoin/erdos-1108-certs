# A list of possible binary prefixes for powerful sums

Paper proof for review. Its two finite inequalities are proved in
[PrefixList.lean](../spectral/PrefixList.lean). No height input is used.
All logs are natural.

Write $F=\sum_{i\in S}i!$ with $S$ a finite nonempty set of positive
indices of minimum $m$. A prefix consists of the $m$ freely chosen bits
at $m+1,\ldots,2m$, with the bit at $m$ fixed to one. Count prefixes
that can give a powerful $F$ with some choice of the bits above $2m$.

* The set of $m$ admitting **no** such prefix has lower natural density at least
  $a/4-3.454a^2/48=0.2109019\ldots$, where $a=1/\log 2$.
* For every large $m$ the number of such prefixes is at most
  $2^{(1-\sigma+o(1))m}$ with $b=2/(3\log 2)$ and
  $\sigma=b/3-3.5b^2/24=0.1856953\ldots$.

These improve the constants from the
[earlier coverage argument](COMPLETE_BOUNDARY_THEOREMS.md#positive-lower-density-of-minima-excluded-for-all-powerful-sums).
The second bound needs a prime estimate on a dyadic interval. We give
that estimate explicitly with constant $3.5$. No subtraction of two
upper bounds on pair counts is used. Neither result implies finiteness.

## 1. Prime-pair inputs

For even $u>0$ put
$$
\mathfrak S(u)=2\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)
\prod_{p\mid u,\ p>2}\frac{p-1}{p-2}
$$
and use zero on odd $u$. We need the following counts of primes $p$
for which $p+u$ is also prime, uniformly for $1\le u=O(\log Y)$ even.

1. For both primes at most $Y$ we use
   $(3.454+o(1))\mathfrak S(u)Y/\log^2Y$ as an upper bound.
   This is the Fouvry–Grupp estimate in the remark after Lemma 2 and
   (2.1) of [Bazzanella, Languasco and Zaccagnini](https://www.research.unipd.it/retrieve/e14fb267-822d-3de1-e053-1705fe0ac030/%5B27%5D.pdf#page=7).
   By their Lemma 3 and partial summation,
   $\sum_{h\ge1}(D-4h)_+\mathfrak S(2h)\sim D^2/4$ as $D\to\infty$.
2. On $Y/2<p\le Y$ we use
   $(3.5+o(1))\mathfrak S(u)(Y/2)/\log^2Y$. Here are the details.
   Apply the upper linear sieve of
   [Wu, Lemmas 2.2 and 2.7](https://arxiv.org/pdf/0705.1652#page=6)
   to the sequence $p+u$ for primes in this interval. Take
   $Q=Y^{4/7-\epsilon}$, $z=Q^{1/2}$ and sieve by primes not dividing
   $u$. For squarefree $q$ coprime to $u$, the model count is
   $(\operatorname{li}(Y)-\operatorname{li}(Y/2))/\varphi(q)$.
   The product $V(z)$ is
   $$(1+o(1))e^{-\gamma}\mathfrak S(u)/\log z$$
   by Mertens' product, since all primes dividing $u$ are below $z$.
   The sieve dimension-one product bound is uniform by deleting factors
   from the ratio for the odd primes. Each remainder sum has a
   well-factorable weight of level $Q$. Restricting to primes below
   $z$ coprime to $u$ preserves this property by multiplying each
   factor in a convolution by the same completely multiplicative
   indicator. Apply Bombieri–Friedlander–Iwaniec (Wu, Lemma 2.7)
   to the **signed remainders** at $Y$ and $Y/2$ with residue $-u$
   and log saving $A=5$. At the smaller endpoint one can use the
   larger allowed level $(Y/2)^{4/7-\epsilon/2}$, since every split
   of that level dominates a split of $Q$. Thus the finitely many
   remainder sums for fixed sieve accuracy are negligible.
   The upper sieve function at 2 is $e^\gamma$. Letting the sieve
   accuracy parameter and then $\epsilon$ tend to zero gives
   $2/(4/7)=3.5$. A pair of primes being counted passes this sieve.

## 2. Integer multiplicity

Suppose a family of sets on $M$ points has multiplicity $k$ with
$\mathbb E k=c/2+o(1)$ and $\mathbb E k(k-1)\le Bc^2/4+o(1)$.
For any fixed positive integer $j$,
$$
\Pr(k>0)\ \ge\ \frac{c}{j+1}-\frac{Bc^2}{4j(j+1)}+o(1).
$$
Indeed $(k-j)(k-j-1)\ge0$ for every positive integer $k$, and the
minorant $(2jk-k(k-1))/(j(j+1))$ is zero at zero.
This is the inequality in `integral_coverage`.

Apply this to windows $[2p-D,2p-1]$ of width
$D=\lfloor c\log M\rfloor$. For the first result take $M=X$,
$X/(2\log^4 X)<p\le X/2$ and count points $m\in[1,X]$,
omitting the point $2p-2$ from each window. For the second take
$M=m$, $m/2<p\le m$ with $2p-D>m$ and count points in $(m,2m]$.
In either setup we may discard $o(M/\log M)$ primes.
The prime number theorem gives the asserted first moment. For the
second factorial moment, the prime pair $p,p+2h$ contributes at most
$2(D-4h)_+$ ordered overlaps. By Section 1, the total is at most
$$
(2B+o(1))\frac{M/2}{\log^2 M}\frac{D^2}{4}
=(Bc^2/4+o(1))M
$$
with the respective constants $B$.

## 3. Eliminating minima

Take $c<a$. For $m=t-d$, $t=2p$, $1\le d\le D$, $d\ne2$, we have
$p\le m<t$ for large $X$. If $F$ is powerful then $p^2\mid F$.
Divide through by $p$ and then modulo $p$ by the unit $m!/p$.
The condition is
$$
0\equiv\sum_{i=0}^{d-1}\epsilon_{m+i}(-1)^i
\frac{(d-1)!}{(d-1-i)!}\pmod p,\qquad\epsilon_m=1.
$$
For $d=1$ this is impossible. For $d\ge3$ the integer sum is
$1\bmod(d-1)$, hence nonzero. The $d=2$ omission is necessary.
Across all $d$ there are $O(2^D)$ integers of size at most $3(D-1)!$.
Each has $O(\log(2D))$ prime divisors in the given range, independently
of $p$. Removing all of them costs $o(X/\log X)$ primes. Every covered
minimum is excluded. Take $j=3$ in Section 2 and let $c\uparrow a$.

## 4. Counting choices when collisions are allowed

Now take $c<b$ and a fixed $m$. Consider the $d=D-1$ bits
from $t-D$ through $t-2$, keeping the last bit at $t-1$ external.
The weights after dividing by $p$ and the unit $(t-D)!/p$ are
$w_i=(-1)^i d!/(d-i)!$ for $0\le i<d$.
Their absolute values increase by factors of at least two.
Thus any nonzero signed difference vector in $\{-1,0,1\}^d$
gives a nonzero integer of size at most $2d!$.

Remove only prime divisors of differences supported on at most $d/2$
coordinates. There are at most
$$
\sum_{h\le d/2}\binom dh 2^h\le 2^{3d/2}
$$
such vectors, so this costs $O(2^{3d/2}\log(2D))=o(m/\log m)$ primes.
On every retained block or subblock of length $e$, two different words
giving the same residue must differ in more than $d/2\ge e/2$ places.
A family of $R$ such words has total ordered Hamming distance at most
$eR^2/2$, since a coordinate with $v$ ones contributes $2v(R-v)$.
The lower bound $(e+1)R(R-1)/2$ then gives $R\le e+1$.
See `prefix_list`.

Order the retained cutoffs increasingly. Truncate each block on the
left at the preceding cutoff if necessary. This leaves disjoint blocks
covering the union except for at most one site per cutoff.
Fix every outside bit. At each step the known earlier positions and the
external bits determine a target residue. All indices at least $t$
vanish modulo $p^2$, so each branch has at most $D$ continuations.
The total list cost is $D^{O(m/\log m)}=2^{o(m)}$.
Section 2 with $j=2$ and $c\uparrow b$ gives the claimed exponent.

[The independent test](../experiments/prefix_list.py) compares the
signed-vector removal with the actual residue classes for $1\le d\le10$
and $d+1<p\le4096$. It also checks the ordered prime tests against
direct divisibility on every prefix for $3\le m\le16$.
Passing these tests is only a necessary condition on a prefix.
