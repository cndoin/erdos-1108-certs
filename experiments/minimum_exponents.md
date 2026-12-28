# Exponents at the two even minima

Write $F=\sum_{i\in S}i!$ with $S$ a nonempty finite set of positive
integers. Suppose $F=y^k$ for integers $y\ge1$ and $k\ge2$.
There is no restriction on how many terms follow the first one
or how far out they occur.

* If $\min S=2$, then **$k$ is an odd prime at most 251**.
* If $\min S=4$, then **$k=2$**.

Combined with the [least-index computation](minimum_windows.md),
this gives a trichotomy up to minimum $10^9$. Squares can start
only at 1 or 4, powers of odd prime exponent only at 1 or 2, and
powers of composite exponent or exponent above 251 only at 1.
The last assertion about 1 is a necessary condition. Nothing here
bounds the exponent at 1 or proves finiteness.

## Minimum 4

Use all 16 prefixes on indices 4 through 8 containing 4. Denote the
prefix by $x$. Every continuation is congruent to $x$ modulo $9!$.
For $p=2,3$ the order $e=v_p(x)$ is fixed whenever $p^{e+1}\mid9!$.
The gcd of the fixed orders is 1 for eleven prefixes, 2 for four,
and 6 for one. Hence $k$ divides 6. But modulo 7 the three possible
terms are $4!,5!,6!$ with residues 3, 1 and $-1$. The first term is
mandatory, giving only 2, 3, 4 as sums. None is a cube modulo 7.
This rules out $3\mid k$. The value $4!+5!=12^2$ attains exponent 2.

## Minimum 2

First $F\equiv2\bmod 3$, ruling out every even $k$. Start with
$x=2!$ and next index $n=3$. For each prefix calculate $e=v_2(x)$.

* If $e<v_2(n!)$, every continuation has order $e$ at 2. Record
  $(n,x,e)$ and stop descending along that branch.
* Otherwise retain both $x$ and $x+n!$ with next index $n+1$.

The [exact check](minimum_exponents.py) ends all branches by $n=256$,
where $v_2(256!)=255$. It gives 9740 terminal prefixes, and their
weights $2^{-(n-3)}$ sum to 1. In fact the attainable orders of $F$
at 2 are exactly

$$
\{1,\ldots,254\}\setminus\{2,6,14,21\}.
$$

Every order recorded is attained by taking the empty continuation.
Since $k\mid e$, it remains to rule out odd composite divisors of
these orders. Consider each terminal prefix separately. For a prime
$p\mid k$ with $2p\le n$ and $p\nmid x$ put $M=p^3$ if $3p\le n$
and $M=p^2$ otherwise. Then $M\mid n!$, so $F\equiv x\bmod M$.
Euler's theorem requires

$$
x^{\varphi(M)/\gcd(k,\varphi(M))}\equiv1\bmod M.
$$

A test is skipped if its hypotheses fail. The following counts are
of pairs consisting of a terminal prefix and an odd composite exponent.

| Test just applied | Remaining pairs |
| --- | ---: |
| Odd composite divisors of the 2-adic order | 9240 |
| 3 | 2844 |
| 5 | 1458 |
| 7 | 717 |
| 11 | 452 |
| 13 | 98 |
| 17 | 77 |
| 19 | 5 |
| 23 | 0 |

Thus $k$ is an odd prime bounded by 254, hence by 251. Examples
$2!+3!=2^3$, $2!+3!+4!=2^5$ and $2!+3!+5!=2^7$ give some
actual exponents. No sufficiency is claimed for the surviving primes.

## Independent arithmetic checks

Run `python3 -S -O minimum_exponents.py` from experiments.
The direct traversal keeps full integers and uses the order of the
computed factorial. The second traversal keeps residues modulo
$2^{255}\prod_{3\le p\le23,\ p\ {\rm prime}}p^3$, uses
$v_2(n!)=n-s_2(n)$, and checks membership in explicitly enumerated
sets of $k$-th power residues modulo $\gcd(p^3,n!)$. This includes
nonunits. The order histograms must agree and the second traversal
must also reject every odd composite exponent. The short
minimum-4 enumeration runs in the same script.
