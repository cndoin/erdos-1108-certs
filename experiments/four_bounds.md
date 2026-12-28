# Finiteness beyond minimum 4, and all exponents at least four

Let $F$ be the sum of at most four distinct factorials with **positive**
indices and let $m$ be the least index. No upper bound on any index is
assumed.

**Powerful numbers.** Only finitely many such sums with **$m\ge5$**
are powerful. Every one must have exactly four terms and belong to
one of the following finite ranges.

| First two indices | Third index $c$ | Fourth index $d$ |
| --- | --- | --- |
| 6, 9 | 10 through 200 | $c<d\le 2p_c-1<3.41\cdot10^{100}$ |
| 10, 12 | 14 through 36 | $c<d\le 2p_c-1\le245147976757$ |
| 14, 17 | 24 | [16 explicit candidates](README-min14.md) |

Here $p_c$ depends on the row and is given in the
[table of bounds](four_bounds.csv). These are necessary conditions.
In particular the enormous first range has not been exhausted.
The finiteness assertion allows the ranges to be empty.

**Perfect powers.** For **$m\ge2$** and any integer $k\ge4$, the
entire list of solutions to $F=y^k$ with positive integer $y$ is

$$
2!+3!+4!=2^5,\qquad 2!+3!+5!=2^7.
$$

In particular four terms never give such a power when $m\ge2$.
For exactly four terms the only remaining perfect-power equations at
$m\ge2$ have the forms $8+c!+d!=y^3$ and $144+c!+d!=y^2$,
with $6\le c<d$ in both. The minimum-1 problem is outside this claim.

## 1. The fourth index

Apply the [four-term minimum theorem](minimum_four.md). Its analytic
estimate and two range computations exclude all minima at least 18.
The exact small cases leave only 6, 10 and 14 when $m\ge5$.
At 14 we already have the claimed finite list. At 6 or 10 the first
two terms are forced and admit a prime of order one (101 or 19).
Hence a third term is necessary and $c$ is at most 201 or 37.
The initial-window tests also give $c\ge10$ or $c\ge14$ respectively.

The repository already contains [217 triple certificates](r3_prefix_certificates.json),
covering all 192 triples at 6 and 25 triples at 10. These include the
redundant $c=13$ at 10. We reuse this work on three terms, described in
the [statement audit](../docs/STATEMENT_AUDIT.md). Each relevant triple
$T_c=m!+b!+c!$ has a certified prime $p_c$ with

$$
T_c\bmod p_c^2 = p_c u_c,\qquad 0<u_c<p_c.
$$

Thus there must be a fourth term, and $d\ge2p_c$ would preserve order
one. This is the [prefix argument](../lean/Erdos1108Certs/PrefixLocking.lean).
The intervals for $(6,9,201)$ and $(10,12,37)$ are empty.
The remaining 214 intervals are finite. At minimum 6 the unique largest
upper endpoint is

    34019143542714492700846705769597040411543384324831849435457230535543547215123160707891200000000000201

at $c=72$, where $u_c=3600$. All other endpoints in that row of the
theorem are below $10^{58}$. At minimum 10 the unique maximum is attained
at $c=22$, with $p_c=122573988379$ and $u_c=9169977600$.
This computation gives an effective upper bound on the largest index.
It does not need a search extending out to that bound.

## 2. The exponent of a perfect power

For $m\ge2$ the [minimum theorem](minimum_four.md) leaves only 2 and 4.
The [short prefix argument](minimum_exponents.md) gives only squares at
minimum 4. There the first two terms must be 4 and 5, by divisibility
by 9. At minimum 2 divisibility by 4 requires the second term 3.
Then $F\equiv2\bmod3$ excludes even exponents. The two-term sum is 8.

Let $c$ be the third index. If $c\ge6$, the 2-adic order is exactly
3 since $16\mid6!$. Otherwise the three-term sums are $32$ and $128$,
giving the two solutions stated above. If a fourth term is added,
the possibilities are as follows.

* At $c=4$, all $d\ge8$ preserve order 5 at 2, leaving $32+d!=y^5$.
* At $c=5$, all $d\ge10$ preserve order 7 at 2, leaving $128+d!=y^7$.

The seven smaller pairs with $c<d$ are checked directly. None gives
a perfect power. The next argument closes the two infinite ranges.

## 3. The two shifted powers

We use the cyclotomic divisor idea described for odd powers in the
[earlier boundary arguments](../docs/COMPLETE_BOUNDARY_THEOREMS.md).
Take $q=5,\ n\ge8$ or $q=7,\ n\ge10$. Suppose $2^q+n!=y^q$.
Then $y=2z$ and $z^q-1=n!/2^q$. Define

$$
J(n)=\prod_{\substack{p\le n\\p\equiv1\bmod q}}p^{v_p(n!)},
\qquad D(n)=\frac{n!}{2^q q J(n)}.
$$

Here and below $p$ denotes a prime. We have $D(n)\mid z-1$.
For $p\not\equiv1\bmod q$ dividing $z^q-1$ we must have
$z\equiv1\bmod p$, by the multiplicative order. The geometric sum
$1+z+\cdots+z^{q-1}$ is then $q\bmod p$, so only $p=q$ can divide it.
For $p=q$ it is $q\bmod q^2$ by expanding at $z=1$. This accounts for
the single loss of a factor $q$. For $n\le1024$ the [integer check](four_bounds.py)
finds $(1+D(n))^q>1+n!/2^q$ in every case.

For $n\ge B=1024$ put $f(t)=\log(t)/(t-1)$ with natural logs.
Legendre's bound gives

$$
\frac{\log J(n)}n \le \sum_{p\le n,\ p\equiv1\bmod q} f(p).
$$

The part through $B$ is less than $5/4$ for both $q$, using
$\log p<0.7\,\mathrm{bitlength}(p)$ and enumerating the primes.
For $t\ge B$, write $P(t)=\pi(t;q,1)$. By the
[Montgomery–Vaughan Brun–Titchmarsh bound](https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem),

$$
P(t) f(t)\le \frac{2}{q-1}\frac{t}{t-1}
 \frac{\log t}{\log(t/q)}
\le \frac12\frac{1024}{1023}\frac{6.9}{4.9}<0.71 .
$$

Here $\log B>6.9$ and $\log q<2$. Since $0<-f'/f\le1/(t-1)$,
partial summation and $t/(t-1)\le1024/1023$ give

$$
\frac{\log J(n)}n <1.25+0.71+0.72\log(n/B).
$$

Adding $\log(2^q q)/n<7/B$ still gives less than
$0.8(\log n-1)$, by comparison at $B$ and the slopes in $\log n$.
As $\log(n!)\ge n(\log n-1)$, it follows that
$D(n)>(n!)^{1/q}$. But $z-1\ge D(n)$ and $z^q=1+n!/2^q$, a contradiction.

## Verification

From experiments run the following using Python 3.11+.

~~~sh
python3 -I -S -O verify_certificates.py --run-negative-tests
python3 -S -O four_bounds.py
~~~

The second script reruns the earlier primality and valuation checks,
computes all remainders again by modular multiplication, and compares
the exact bounds to the table. It checks the seven small pairs, the two
shifted-power ranges through 1024 and the rational estimates. For full
coverage of the minima, also run both executables in the
[minimum proof](minimum_four.md). For the 16-candidate refinement
use the [separate verification](README-min14.md).

The results are unconditional computer-assisted arguments for review.
The new bounds and power classification have no Lean formalization.
