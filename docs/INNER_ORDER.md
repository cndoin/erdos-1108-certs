# Counting minima uniformly in a lower bound on the exponent

**Unconditional paper proof for review.** This strengthens the
[power saving for large exponents](NODES.md). The new step retains
the valuation after stripping the first quotient in Legendre's formula.
[InnerOrder.lean](../spectral/InnerOrder.lean) checks three identities
and implications used in this step.

## 1. Result

For $X,K\ge2$ let $E(X,K)$ count the integers $2\le m\le X$ admitting
**any** positive binary factorial sum of minimum $m$ which is a
$k$-th power for some integer $k\ge K$. With an absolute constant,
$$
          E(X,K)\ll X^{0.942}+\frac{X\log^2(2X)}{K}.                    \tag{1}
$$
In particular, for any fixed $\alpha>0$ the number of $m\le X$
allowing $k\ge m^\alpha$, $k\ge2$, is
$$
                O_\alpha(X^{0.942}+X^{1-\alpha}\log^2(2X)).
$$
Use (1) on dyadic intervals with the corresponding lower bound
there, reducing $\alpha$ to $1/2$ if larger. This gives a power
saving for **every** fixed $\alpha>0$. For fixed small $K$, the
[all-exponent sieve](OFFSET_SIEVE.md) gives a better estimate than
(1). Neither estimate excludes infinitely many minima.

## 2. Reduction to one shifted multiple

Work first in $X\le m<2X$ and put $L=\log X$. We may assume $X$
large and $K>L^2$, since otherwise the trivial count suffices.
The [six-prime interpolation](NODES.md#3-away-from-multiples-of-the-exponent)
already counts all $m$ with a solution satisfying
$\operatorname{dist}(m,k\mathbb Z)>100L$ by $O(X^{0.942})$.
That part of the proof used no power-size lower bound on $k$.

Otherwise write $m=kB+r$ with $|r|\le100L$. Choose $h\in\{3,4,5,6\}$
such that $m+h$ is even and $s=r+h\ne0$. The argument at the start of
[Section 4](NODES.md#4-near-a-multiple-of-the-exponent) still applies.
To make the uniformity explicit, every prime $p>200L$ dividing $m+h$
is at most $m$ and satisfies
$$
                    k\mid v_p(m!),\qquad p>k/(10L).
$$
Indeed the evaluation at $-h$ is nonzero and bounded by 360,
so the normalized sum is a unit at $p$. If $p\le k/(10L)$, the digit
sum would lie strictly between $100L$ and $k/2$ and be congruent to
$r\bmod k$. This is impossible for $k>L^2$ and large $L$.
The case in which all prime factors of $m+h$ are at most $200L$
costs $X^{o(1)}$ in total by the binomial count in that section.

It remains to count using a single such prime $p>200L$. Put
$$
          m+h=p(a+1),\qquad a=\lfloor m/p\rfloor\ge1,\qquad
          b=v_p(a!).
$$
Since $h<p$, these definitions agree. Legendre gives
$v_p(m!)=a+b$ and $b\le a/(p-1)\le 2X/(p(p-1))$. Thus
$$
                 a\equiv-b\pmod k,\qquad
                 p(1-b)\equiv s\pmod k,\qquad 0<|s|\le 101L .           \tag{2}
$$
For fixed $p,b$, all possible $a$ are in an interval of at most $p$
consecutive integers. Indeed two values of $a$ with different
$\lfloor a/p\rfloor$ have strictly ordered valuations since the
first term of Legendre is strictly ordered and all others are
weakly ordered. These are the finite steps `strip_quotient`,
`inner_residue` and `order_level`.

## 3. Counting one exponent

For any integer $c$ and positive integer $k$, the number of
pairs $(z\bmod k,s)$ with $cz\equiv s\bmod k$, $0<|s|\le H$,
is $2g\lfloor H/g\rfloor\le 2H$, where $g=\gcd(c,k)$.
In an interval of length $U$ this gives $O(H(1+U/k))$ pairs.
Excluding $s=0$ is essential. We will use this with $H=101L$ and
either $z=p$ or $z=1-b$.

### 3a. Primes greater than $k$

Split into $O(L)$ ranges $P<p\le2P$ starting at $P=k$.
For each fixed $b$ the second congruence in (2) gives $O(LP/k)$
pairs $(p,s)$. For positive $b$ there are $O(X/P^2)$ choices of
$b$, and given $p,b$ there are $O(P/k)$ choices of $a$ by the
order level and first congruence. This costs $O(XL/k^2)$ per range.

For $b=0$, the first congruence and $a\ge1$ leave at most
$2X/(Pk)$ choices of $a$, with no additive one. This costs
$O(XL/k^2)$ as well. Thus this case costs $O(XL^2/k^2)$ per $k$.

### 3b. Primes at most $k$

Here $b=0$ is impossible since it implies $a<p$ and $k\mid a$.
For a fixed $p,b$ the order level has length at most $k$, so there
is at most one $a$ from (2).

For $k\le X^{1/3}$ fix $p$ first. Counting $z=1-b$ with the second
congruence gives $O(L(1+X/(p^2 k)))$ pairs $(b,s)$. Summing even
over integers $k/(10L)<p\le k$ gives
$$
              O(kL+XL^2/k^2)=O(XL^2/k^2).
$$
For $k>X^{1/3}$ fix $b$ first. There are $O(XL^2/k^2)$ positive
values by $p>k/(10L)$. For each, (2) gives $O(L)$ pairs $(p,s)$
with $1\le p\le k$. The total is $O(XL^3/k^2)$ per $k$.

## 4. Summation

Given $p,a,h$ the minimum is determined. The four choices of $h$
are absorbed by an absolute constant. Summing Section 3 gives
$$
           O(XL^2/K+X^{2/3}L^3)
$$
since the larger logarithmic loss occurs only above $X^{1/3}$.
The second term is absorbed by $X^{0.942}$. Adding the two
exceptions of Section 2 and summing the dyadic bounds proves (1).

[Exact checks](../experiments/inner_order.py) compare to direct
factorial orders, including 18,662 order levels, 22,952 signed
residues and 32,912 complete-period counts. The checks do not
cover the asymptotic argument or its constants.
