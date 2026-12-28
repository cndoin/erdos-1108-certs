# A positive density of forbidden least indices for powerful sums

For a nonempty finite set $S$ of positive integers put
$m=\min S$ and $F(S)=\sum_{i\in S} i!$. An integer is powerful if
every prime dividing it occurs with exponent at least two.

**Proposition 1.** The set of $m$ for which **every** such $F(S)$
has a prime of order one has lower natural density at least

$$
\frac{\lambda_2}{2}-\frac{3.454\,\lambda_2^2}{12}
>0.2109,\qquad \lambda_2=\frac1{2\log 2}.
$$

**Proposition 2.** For every sufficiently large $m$, at most
$2^{0.89m}$ of the binary strings on $[m,2m)$ can extend to a
powerful sum of minimum $m$. The bound allows every finite choice
of later terms.

Both statements are unconditional. They concern different counts.
The first can eliminate all extensions of a given minimum. The
second bounds the number of initial strings even at other minima.
These results do not settle finiteness. The [finite table](minimum_windows.md)
uses no asymptotic estimates.

## Prime intervals

Use natural logarithms. We give the moment calculation explicitly
because a factor of two enters through the even prime gaps.
For primes $p\le z$ take the intervals of integers

$$
I_p=[2p-h,2p),\qquad h\asymp\log z.
$$

Let $W(n)$ count the intervals containing $n$. Intervals may be
discarded. We use this unconditional prime-pair estimate, uniform for
$1\le d\ll\log z$,

$$
\#\{p,p+2d\text{ prime},\ p+2d\le z\}
 \le (B+o(1))\mathfrak S(d)\frac{z}{\log^2 z},\qquad B=3.454,
$$

$$
\mathfrak S(d)=2C_2\prod_{\substack{q\mid d\\q>2}}\frac{q-1}{q-2},
\qquad C_2=\prod_{q>2}\left(1-\frac1{(q-1)^2}\right),
$$

where the products are over primes. See Bazzanella, Languasco and
Zaccagnini, [*Prime numbers in logarithmic intervals*](https://arxiv.org/pdf/0809.2967),
Lemma 2, the following remark on Fouvry–Grupp for polylogarithmic
shifts, and the conversion to unweighted counts. One can restrict
both primes to $[z/\log^4 z,z]$ at a cost $O(z/\log^4 z)$ per gap,
and their logs there are $(1+o(1))\log z$.

With this normalization $\sum_{d\le D}\mathfrak S(d)\sim2D$.
Indeed expand the finite product over odd squarefree $a\mid d$
with coefficient $\prod_{q\mid a}1/(q-2)$. After averaging over $d$
the series is dominated by the summable series with the additional
factor $1/a$. Its Euler product is
$\prod_{q>2}(1+1/(q(q-2)))=1/C_2$.

An unordered pair at prime gap $2d$ has overlap $(h-4d)_+$.
Discard the prime 2. By partial summation
$\sum_{d<h/4}(h-4d)\mathfrak S(d)\sim h^2/4$.
Consequently the second factorial moment over all integers satisfies

$$
\sum_n W(n)(W(n)-1)
 \le (B+o(1))\,\frac{z h^2}{2\log^2 z}.
$$

For each positive integer $j$ and integer $w\ge0$ we have

$$
\mathbf 1_{w>0}\ge\frac{2w}{j+1}-\frac{w(w-1)}{j(j+1)}.
$$

For $w>0$ the difference times $j(j+1)$ is
$(w-j)(w-j-1)\ge0$. This converts the two moments to a lower
bound for the length of the union.

## Proof of Proposition 1

Take $z=X/2$, $h=\lfloor (1-\varepsilon)\log X/\log 2\rfloor$
with $0<\varepsilon<1$, and discard primes $p\le h$. For an integer
$m\in I_p$ write $t=2p-m$. We have $v_p(m!)=1$, and
$F(S)/m!$ reduces modulo $p$ to

$$
1+\sum_{1\le j<t} a_j\prod_{i=1}^j(i-t),\qquad a_j\in\{0,1\}.
$$

This is the [window identity](minimum_windows.md). For $t=1$ or
$t\ge3$ the integer cannot vanish, in the latter case by reduction
modulo $t-1$. Discard any prime dividing one of these integers for
any such $t\le h$. There are $O(2^h)$ integers, each of absolute
value at most $3(h-1)!$, so the number of discarded primes is
$O(2^h h\log h)=o(X/\log X)$. For each remaining prime remove the
single position $2p-2$ from its interval, since the two initial
terms can cancel there. This removes at most $O(X/\log X)$ integers
from the union. Every remaining position forces order one.

Before removing the single positions, the prime number theorem gives
$\sum W(n)/X\to\lambda=(1-\varepsilon)\lambda_2$. The second factorial
moment divided by $X$ is at most $B\lambda^2+o(1)$. All intervals lie
in $[1,X]$. Apply the union bound above with $j=3$ and then take
$\varepsilon\downarrow0$.

## Proof of Proposition 2

This time use $z=m$ and $h=\lfloor(1-\varepsilon)\log m/\log 3\rfloor$.
Keep only primes $(m+h)/2<p\le m$, so that $I_p\subset[m,2m)$ and
$v_p(m!)=1$.

For a fixed prefix before $I_p$, divisibility by $p^2$ determines
a target for the sum of the window terms divided by $p$, modulo
$p$. All terms with index at least $2p$ vanish modulo $p^2$.
The coefficient of the bit at $2p-1-i$ after division by $p$ is
a common unit times $(-1)^i/i!$ modulo $p$, since the product
from $2p-i$ to $2p-1$ is $(-1)^i i!$ modulo $p$.
Thus any two words giving the same target satisfy

$$
p\ \Big|\ (h-1)!\sum_{i=0}^{h-1}\frac{(-1)^i b_i}{i!},
\qquad b_i\in\{-1,0,1\}.
$$

Remove primes dividing any **nonzero** integer on the right.
There are at most $3^h$ integers of size at most $3(h-1)!$, so
again only $o(m/\log m)$ primes are removed. The only rational
zero differences have $b_0=b_1$ and all later $b_i=0$.
Indeed the absolute tail from $i=2$ is at most $e-2<1$.
For $i\ge2$ the sum of later reciprocal factorials is less than
$1/i!$. It follows that at most two binary words fit a target,
even after any specified bits in the window are fixed.

Set $\lambda=(1-\varepsilon)/(2\log 3)$. On dividing by $m$,
the first moment tends to $\lambda$ and the second factorial
moment is at most $2B\lambda^2+o(1)$. The latter deliberately uses
the full prime-pair bound up to $m$, despite retaining only the
upper half. The union of the retained intervals therefore has size

$$
\ge m\left(\frac{2\lambda}{5}-\frac{2B\lambda^2}{20}-o(1)\right)
$$

by $j=4$. At $\varepsilon=0$ the coefficient exceeds $0.1105$.
Fix a sufficiently small positive $\varepsilon$ to keep it above
$0.11$ with a fixed margin.

Process intervals in increasing endpoint order. At each step assign
all previously unassigned positions up to that endpoint. Positions
in any gap are free. For each earlier assignment the fresh portion
of the new interval has at most two choices by the target calculation,
including when the intervals overlap. No later assignment can change
the test. Thus the number of possible strings is at most

$$
2^{m-|\bigcup I_p|+\#\{p\ {\rm retained}\}}.
$$

The number of primes is $O(m/\log m)$, proving the stated bound.

## Other inputs and limitations

Replacing the pair estimate by its weaker classical version with
$B=4$ gives a lower density greater than $0.187$ in Proposition 1
and, using the same argument with $j=4$, at most $2^{0.902m}$
strings in Proposition 2 for large $m$. The margin in the latter
comparison uses $2\lambda/5-8\lambda^2/20>0.099$ at
$\lambda=1/(2\log 3)$.

The order-one mechanism is related to
[Brindza and Erdős (1991)](https://doi.org/10.1017/S1446788700033255).
The arguments above use unrestricted binary words in a short interval
before twice a prime. No conjecture on prime gaps or on abc is assumed.
These are research arguments for review, without Lean formalization.
