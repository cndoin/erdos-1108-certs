# A uniform bound on powerful prefixes of one factorial word

**Paper proof for review using the [external truncated height inequality](HEIGHT_REPLAY.md).**
The divisibilities are checked in [ModulusSimple.lean](../spectral/ModulusSimple.lean).
Throughout, $S(a)=\prod_{v_p(a)=1}p$ for positive integers $a$, with
empty product one. Thus $S(a)=1$ exactly for powerful $a$.

## 1. Results

For any choice of distinct positive factorials through $N!$, let $A_i$
be the sum of the chosen factorials through $i!$. Count a prefix only
at a chosen index $i$. For each fixed $0<\epsilon<1/2$,
$$
\#\{i\le N:\ i\text{ chosen},\ \log S(A_i)<(1/2-\epsilon)i\}
  \ll_\epsilon \log^2(2N).                                             \tag{1}
$$
In particular **at most $O(\log^2(2N))$ prefixes are powerful**, uniformly
in the word and in its minimum. This complements the
[bound on suffixes](SUFFIX_SUPPORT.md) in the other direction.

There is a local result allowing arbitrary branching. Fix any bits
below $n$, and fix $0<c<1/2$. Among **all** nonempty subsets of
$$
                  [n,n+\lfloor cn/\log n\rfloor]
$$
at most $O_c(1)$ yield a powerful total when appended to the fixed bits.
No lower bound on the number of selected bits is needed. If the fixed
part is odd, one may take any $c<1/2+\log 2$ with $c>0$.

These bounds still allow isolated solutions at arbitrarily large
indices. They do not settle either finiteness question.

## 2. The arithmetic of one residue class

Take $M\ge1$ and a residue class modulo $M$. For any positive $A$ in
the class put
$$
 g=\gcd(A,M),\quad b=\gcd(S(M),g),\quad D=(M/g)b,\qquad
 T=\log(M/g),\quad W=\log D.
$$
These are constant on the class. In particular $S(M)\mid D$:
an order-one prime of $M$ either divides $g$ or remains in $M/g$.
Let $R(A)=\prod_{p\mid A,\ p\nmid M}p$. We have
$$
  R(A)^2gb\mid A\,S(A),\qquad
  R(A)^2g^2 S(M)\mid M A\,S(A).                                       \tag{2}
$$
For the first relation, outside $M$ a prime of order one is counted
again in $S(A)$, and larger orders already pay twice. At primes in
$b$ there is one copy in $g$ and at least two on the right.
Elsewhere $g\mid A$ suffices. The second relation also follows since
$g S(M)\mid M b$. These are `reduced_radical` and `modulus_simple`.
In particular, for any fixed $0<\delta<1$,
$$
 A\,S(A)\le M D^{1-\delta}
 \quad\Longrightarrow\quad
 \log R(A)\le T-\tfrac12\delta W.                                      \tag{3}
$$
Indeed $2\log R(A)\le T+\log(A/M)+\log S(A)-\log b$.

## 3. Counting in the progression

**Claim.** If $\log\operatorname{rad}(M)\le CW$, the class contains
only $O_{\delta,C}(1)$ positive integers satisfying (3)'s hypothesis.
Both the modulus and the residue may vary.

There is at most one such integer below $M$. For the others,
$0\le\log(A/M)\le W$, so bounded $W$ is immediate. Take $W$ large.
Partition into boundedly many bands
$$
               uW\le\log(A/M)\le(u+\eta)W,\qquad \eta=\delta/8,
               \qquad 0\le u\le1.
$$
For each ordered $k$-tuple in one band with repetitions permitted, set
$x=A_0/M$ and $t_i=(A_i-A_0)/M$ for $1\le i<k$.
Then $t_i$ are integers,
$$
  T+uW\le h(x)\le T+(u+\eta)W,\qquad h(t_i)\le (u+\eta)W.
$$
Use the divisor on $(\mathbb P^1)^k$ of
[the progression argument](CLUSTER_GRID.md#2-a-uniform-bound-inside-one-progression):
$x=0$, $x=\infty$ and the closures of $x+t_i=0$.
It has simple normal crossings. Its log canonical height is
$(k-1)h(x)-\sum_i h(t_i)+O(1)$, at least
$(k-1)(T-\eta W)+O(1)$. The lower bound for $h(x)$ includes
the size of $A_0/M$, canceling the band location $u$.

Every prime dividing $M$ costs at most one $\log p$ for the entire
tuple in the truncated count. At every other prime, meeting the
boundary requires divisibility of some $A_i$. Thus (3) gives
$$
 N^{(1)}\le CW+k(T-\delta W/2)+O(1).
$$
The ample height with all degrees one is at most $3kW+O(1)$.
Since $T\le W$, choose a fixed $k$ with $k\delta/4>C+1$,
then a positive rational height-error coefficient less than
$\delta/24$. The truncated height inequality forces **all** tuples
in the band into one fixed proper closed set for sufficiently large
$W$. In detail, the lower bound minus the count and the error is
at least $(k\delta/4-C-1)W+O(1)$.

On the affine chart a nonzero polynomial vanishes on that closed set.
Substitution of the displayed coordinates is an invertible linear
change over $\mathbb Q$ at each $M$. It preserves nonvanishing and
the degree bound. The resulting polynomial vanishes on the entire
Cartesian power of the set of possible $A$ in the band. Hence that
set has size at most its degree by [cluster_grid](../spectral/ClusterGrid.lean).
The number of bands is fixed, proving the claim.

## 4. Consequences for factorials

Take $M=n!$. By the prime number theorem,
$$
 \log D\ge\log S(n!)=\vartheta(n)-\vartheta(n/2)=(1/2+o(1))n,\qquad
 \log\operatorname{rad}(n!)=(1+o(1))n.
$$
The equality for $S(n!)$ follows since exactly the primes in $(n/2,n]$
have order one. Thus $C=3$ suffices eventually. For an odd residue,
$2\nmid g$, and for $n\ge4$ the prime 2 is absent from $S(n!)$.
Consequently $\log D\ge(1/2+\log 2+o(1))n$ by Legendre's formula.

All completions in Section 1 have the same residue modulo $n!$,
and $\log(A/n!)\le(c+o(1))n$ by factorial growth. For powerful $A$
this gives the hypothesis of (3) with a fixed positive $\delta$.
Distinct choices give distinct integers by factorial dominance.
This proves both local results.

For (1), cover any dyadic range $[Y,2Y)$ by $O_\epsilon(\log(2Y))$
successive intervals of the above form, now taking $c=\epsilon/4$.
At a chosen endpoint $i$ in the interval starting at $n$, a prefix
counted in (1) has
$$
 \log(A_i/n!)+\log S(A_i)
     \le (1/2-3\epsilon/4+o(1))n.
$$
Again (3) applies with fixed positive $\delta$, and the low bits
are common to all these prefixes. Summing over dyadic ranges proves
(1). For an odd word one can likewise replace the threshold by
$(1/2+\log 2-\epsilon)i$.

## 5. Finite checks

[The test](../experiments/modulus_simple.py) checks (2) and $S(M)\mid D$
on $360000$ positive pairs. It checks the factorial formula, the
class invariants and the power of 2 in the odd case on $98304$
class instances. At $n=2,3$ the power of 2 is already accounted for
in $S(n!)$. The checks do not bound the exceptional polynomial's degree.
