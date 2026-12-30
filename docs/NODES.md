# A power saving for possible minima at large exponents

**Unconditional paper proof for review.** There is no restriction on
the number or size of the other indices. The [Lean file](../spectral/Nodes.lean)
checks the finite table for interpolation and the elimination identity
for one of the large-prime cases. The counting argument is on paper.

## 1. Statement

Fix $0<\eta<1/4$. Among $m\le X$ the number admitting a positive
binary factorial sum with minimum $m$ equal to a $k$-th power
for **some** $k\ge m^{1/4+\eta}$ is at most
$$
                   O_\eta(X^{0.942})+X^{1-2\eta+o(1)} .                 \tag{1}
$$
For example, the exponent $0.942$ suffices for $k\ge m^{0.28}$.
This is a power saving in the range of the [large-exponent prefix
bound](CROSSING.md). The [inner-order argument](INNER_ORDER.md)
subsequently extends the power saving to $k\ge m^\alpha$ for every
fixed $\alpha>0$. The [all-exponent sieve](OFFSET_SIEVE.md)
still applies to fixed exponents. No estimate here
bounds the number of solutions at one minimum.

Count on $X\le m<2X$, with $X$ large, and write
$$
 F=m!D,\qquad D=1+\sum_{j\ge1}\epsilon_j(m+1)\cdots(m+j),
                 \qquad \epsilon_j\in\{0,1\}.
$$
By [the even-base bound](EVEN_BASE.md), $k\le m+3$.
Use $L=\log X$ and split according to the distance from $m$ to
$k\mathbb Z$. The two mechanisms are different. Far away, at six
small primes the normalized sum must vanish to high order. Near
a multiple, one shifted even number either has only small prime
factors or yields a divisor that restricts $k$.

## 2. Six complete residue systems

For binary digits let
$$
       P(x)=1+\sum_{1\le j<H}\epsilon_j(x+1)\cdots(x+j),
                       \qquad H\ge16.
$$
For $h=3,\ldots,p+2$ the factor $x+h$ kills all terms of index
$j\ge h$ at $x=-h$. These $p$ arguments cover all residues mod $p$.
The following table gives upper bounds $d_p$ for $v_p(P(-h))$
at **every** listed argument for the row and every word.

| $p$ | 2 | 3 | 5 | 7 | 11 | 13 |
|---|---|---|---|---|---|---|
| $d_p$ | 3 | 3 | 4 | 3 | 4 | 4 |

The kernel computation `bounded_node` starts at 1 and multiplies
the running product by $-(h-1),\ldots,-1$ in order, branching on
the inclusion of each product. The Boolean test at each leaf rules
out divisibility by $p^{d_p+1}$. An independent computation uses
the factorial quotients $(-1)^j(h-1)!/(h-1-j)!$.
The cubic $1+(x+1)+(x+1)(x+2)(x+3)=(x+2)^3$ illustrates why
simple-root lifting alone would be insufficient.

### A short interpolation argument

Let $P\in\mathbb Z[x]$ be any polynomial, $x_0$ an integer and
$v_p(P(x_0))\le d$, $d\ge1$. Among integers $x\equiv x_0\bmod p$
with $p^e\mid P(x)$ there are at most $d$ distinct residue classes
modulo $p^s$ for $s=\lfloor e/d\rfloor$.

For $s\le1$ this is immediate. Otherwise take $d+1$ points $x_i$
in different classes. Interpolate the values at them by a polynomial
of degree at most $d$. At $x_0$ the Lagrange term from $x_i$ has
order at least
$$
                   e+d-d(s-1)>d,
$$
since every numerator difference is divisible by $p$ and every
denominator difference has order at most $s-1$. The interpolant
is the remainder after division by the monic polynomial
$\prod_i(x-x_i)$, so the difference from $P$ at $x_0$ is divisible
by $p^{d+1}$ as well. This is impossible.

## 3. Away from multiples of the exponent

Suppose $\operatorname{dist}(m,k\mathbb Z)>100L$. Set
$$
 A=\sum_{p\text{ in table}}\frac{\log p}{(p-1)d_p}
       =0.7362309\ldots,\qquad H=\lfloor L/A\rfloor .
$$
For each of the six primes,
$$
       (p-1)v_p(F)\ge m-s_p(m)>m-100L ,
$$
by Legendre's formula and the base-$p$ digit sum bound
$s_p(m)\le(p-1)(1+\log m/\log p)$. The left side is a multiple
of $k$, hence greater than $m+100L$. It follows that
$v_p(D)\ge e_p=v_p(H!)$, since $(p-1)e_p\le H$.
Every discarded term starting at $j=H$ is divisible by $H!$
after division by $m!$, by the binomial coefficient identity.
Thus $P(m)\equiv0\bmod p^{e_p}$ simultaneously for all six primes.

For each of at most $2^{H-1}$ polynomials use interpolation with the
representatives in Section 2. By the Chinese remainder theorem this
leaves at most $\prod_p p d_p$ classes modulo
$$
           M=\prod_p p^{\lfloor e_p/d_p\rfloor},\qquad
           \log M=AH+O(\log H)=L+O(\log L).
$$
Here $e_p=H/(p-1)+O(\log H)$ for the fixed primes. The number of
minima in this case is at most
$$
            O(2^H(1+X/M))\le X^{(\log2)/A+o(1)}=O(X^{0.942}).
$$
The strict inequality $(\log 2)/A<0.942$ is checked by clearing
denominators and comparing integers. No summation over $k$ occurs.

## 4. Near a multiple of the exponent

Now write $m=kB+r$ with $|r|\le100L$ and $B\ge1$.
Work in a dyadic interval $K\le k<2K$, with
$K\gg X^{1/4+\eta}$ and $B\ll X/K$. Choose an offset
$h\in\{3,4,5,6\}$ such that $m+h$ is even and $r+h\ne0$.
There are two choices of the required parity, so this works for
negative $r$ as well. Each prime factor of $m+h$ is at most $m$.

For $p\mid m+h$ and $p>200L$, the evaluation at $-h$ is a nonzero
integer of absolute value at most $3(h-1)!<p$ for large $X$.
Indeed it equals 1 modulo $h-1$. Hence $p\nmid D$ and
$k\mid v_p(m!)$ by the [offset test](OFFSET_SIEVE.md#2-primes-working-for-every-choice-of-digits).
Consequently $s_p(m)\equiv r\bmod k$. The units digit gives
$s_p(m)\ge p-h>100L$. For $p\le k/(10L)$ the trivial digit
bound gives $s_p(m)<k/2$, a contradiction. Thus every prime
factor is either at most $200L$ or greater than $k/(10L)$.

If only the small primes occur, there are $X^{o(1)}$ possibilities
for $m+h$ in total. Indeed there are $O(L/\log L)$ primes through
$200L$ by Chebyshev and the sum of their exponents is $O(L)$.
Counting nonnegative vectors by a binomial coefficient gives log
cost $O(L\log\log L/\log L)$. Otherwise fix a prime factor
$p>k/(10L)$. Write $v_p(m!)=kt$ with $t\ge1$.

### 4a. The case $p\le\sqrt m$

Here $s_p(m)=O(\sqrt X)$ uniformly since $\log p\gg\log X$.
Legendre gives
$$
             b=(p-1)t=B+(r-s_p(m))/k .
$$
For each $B$ this leaves $O(1+\sqrt X/K)$ possible integers $b$.
For each, $p-1\mid b$, allowing $X^{o(1)}$ choices of $p$ by the
[elementary divisor estimate](OFFSET_DIVISORS.md#4-converting-divisor-counts-to-bounds-for-the-exponent).
Since $0<|r+h|<p$ and $p\mid kB+r+h$, we have $p\nmid B$.
Thus $k$ is fixed modulo $p$ and has $O(L)$ choices in its
dyadic interval.

### 4b. The case $p>\sqrt m$

Legendre gives $kt=\lfloor m/p\rfloor$, so $t\ll\sqrt X/K$.
Because $p\mid m+h$ and $0<h<p$,
$$
 m+h=(kt+1)p,\qquad kt+1\mid t(r+h)-B .
$$
The last assertion follows by multiplying $m+h=kB+r+h$ by $t$
and subtracting $(kt+1)B$ (`shifted_elimination`).
The right side is nonzero, since $B\gg X/K$ whereas
$t|r+h|\ll\sqrt X L/K$. For each $B,t,r,h$ there are therefore
$X^{o(1)}$ possible divisors $kt+1$, each determining $k$.

Summing both cases over the $O(L)$ signed remainders, four offsets,
$O(X/K)$ integers $B$ and the dyadic ranges yields at most
$$
       X^{o(1)}\left(X^{3/4-\eta}+X^{1-2\eta}\right)
                    \le X^{1-2\eta+o(1)} .
$$
This and Section 3 give (1) after summing dyadic intervals of minima.

## 5. Checks

[The control program](../experiments/nodes.py) reproduces the six
rows, checks the logarithmic comparison exactly, tests 3,072 lifting
cases (including singular residues) and checks 6,260 shifted divisions.
The finite certificate and checks do not formalize the interpolation,
asymptotic estimates or the resulting power saving.
