# Excluding prescribed initial patterns

Paper argument using [Jia's short-interval theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1).
[Template.lean](../spectral/Template.lean) proves the two finite
implications about a cutoff prime and about counting starts.
The bounds allow arbitrary later factorial digits.

## 1. Statement

Fix $\lambda>1/20$, $0\le\rho<19/20$ and $B>0$.
At scale $X$, choose **any** family of at most $X^\rho$ strings of
length $H=\lfloor X^\lambda\rfloor$, with first digit 1 and remaining
digits in $\{-1,0,1\}$. The family must be common to the whole interval
$[X,2X)$ but can change with $X$.

Except at $O_{\lambda,\rho,B}(X/\log^B X)$ integers $x\in[X,2X)$,
none of the prescribed strings can be the first $H$ digits of a sum
$$
F=\sum_{i\ge0}c_i(x+i)!,\qquad c_0=1
$$
which is divisible by $p^2$ for all primes $p$ with
$3\le 2p-x\le H$. One may restrict the test to $2p-x\le X^\alpha$
for a suitable fixed $1/20<\alpha<\min(\lambda,1/2)$.
The later digits can be arbitrary integers of finite support.
In particular, a powerful sum satisfies the restricted tests, since
$p\le x$ and all terms already contain $p$.

The exceptional set depends on the chosen family. We make no assertion
that one set works for every family.

## 2. Proof

Choose $\alpha$ sufficiently close to $1/20$ from above so that
$\rho+\alpha<1$ and $\alpha<\lambda$. Choose
$1/20<\alpha'<\alpha$ close enough to $\alpha$ that
$\rho+2\alpha-\alpha'<1$. Both exponents can be arbitrarily close
to $1/20$, as required for Jia's theorem. With $n=\lfloor x/2\rfloor$,
that theorem gives $\gg X^{\alpha'}/\log X$ primes in
$(n,n+n^{\alpha'})$ except for $O_B(X/\log^B X)$ starts. Each $n$
has at most two preimages, and endpoints can be discarded. Removing
offsets 1 and 2 loses at most two primes. For large $X$ the remaining
primes have $3\le h=2p-x\le X^\alpha$.

For a single pattern and such $h$ form the integer
$$
E_h=\sum_{i=0}^{h-1} c_i(-1)^i\frac{(h-1)!}{(h-1-i)!}.
$$
Since $E_h\equiv1\bmod (h-1)$, this is nonzero. The lower cutoff matters:
$E_2$ vanishes when $c_1=1$. We also have $|E_h|\le3(h-1)!$.
In the range in question $p\le x<2p$. Dividing by $x!$ cancels
exactly one copy of $p$ and substitution of $-h$ for $x$ modulo $p$
gives $p\mid E_h$ whenever $p^2\mid F$. The terms starting at $x+h$
give zero in this substitution. See `template_prime`.

Since $p\gg X$, each $E_h$ has $O(X^\alpha)$ such prime divisors.
Together the patterns and offsets produce $O(X^{\rho+2\alpha})$
pairs $(h,p)$. Each pair specifies a **single** $x=2p-h$.
Each nonexceptional start admitting one of these patterns needs
$\gg X^{\alpha'}/\log X$ pairs. By `template_starts` there are
$O(X^{\rho+2\alpha-\alpha'}\log X)$ such starts, which is smaller
than the stated error.

## 3. Consequences for the initial digits

The following hold outside $O_B(X/\log^B X)$ starts in $[X,2X)$.

* In the first $\lfloor x^{0.051}\rfloor$ bits of any powerful sum
  starting at $x$, there are at least **20 selected positions**,
  **19 omissions** and **19 changes** between adjacent bits.
  Indeed the families with at most 18 additional selections, at most
  18 omissions, or at most 18 changes have combined size
  $O(X^{18\cdot0.051})$. Apply the theorem with length
  $\lfloor X^{0.051}\rfloor$ and $\rho=0.93$.
* For every fixed $\epsilon>0$ and fixed $\lambda>1/20$, no initial
  segment of length $\lfloor x^\lambda\rfloor$ has a period
  $\le(0.95-\epsilon)\log_2 x$. A period $j$ permits at most $2^j$
  strings, so summing up to the bound with $2X$ in place of $x$
  still fits a fixed $\rho<0.95$. The same argument forbids binary
  linear recurrences over $\mathbb F_2$ of order
  $\le(0.475-\epsilon)\log_2 x$ on this segment, including the initial
  values in the count. An order $j$ has at most $2^{2j}$ choices.
* Consider **two** different powerful words of the same minimum $m$,
  and their first differing index $x$, with
  $x+\lfloor x^{0.051}\rfloor\le2m$. If $x$ is outside the exceptional
  set, the next $\lfloor x^{0.051}\rfloor$ positions starting at $x$
  include at least 20 differences. Subtract in the direction making
  the first difference $+1$. Both words are divisible by $p^2$ for
  every tested prime since $p\le m$. The signed patterns with at most
  18 more nonzero digits still number $O(X^{18\cdot0.051})$.
  The exception here is on the **first difference**, not on $m$.

## 4. Extending the range for sparse prefixes

There is also a uniform-in-$m$ consequence with a weaker saving than
the [power saving](SPARSE_CODE.md). For any fixed $B>0$ and
$\beta<19/20$, for all sufficiently large $m$ and $1\le r\le m^\beta$,
the fraction of extendible patterns with exactly $r$ selections or
exactly $r$ omissions in $(m,2m]$ satisfies
$$
P_m(r)\le (\log m)^{-Br}.
$$

Take $\theta$ just above $1/20$ with $\theta+\beta<1$. Use the cells
in Section 2 of the sparse proof with $L=\lceil m^\theta\rceil$.
Use the threshold $10^{-3} L/\log m$ for good cells.
For all large $m$, every integer $n$ in the first $L$ units of a bad
cell is an exception to Jia's theorem: its whole test interval lies
in the cell and $0.005 n^\theta/\log n>10^{-3}L/\log m$.
Thus the bad cells have total length $O_B(m/\log^{B+2}m)$.
The same collision averaging and choice of one cutoff per good cell
leave $U\ll_B m/\log^{B+2}m+L^2\log m$ outside bits.
Take $z=2r\log^B m/m$. Then $zL=o(1)$ and $z(U+m/L)=o(r)$.
The weighted count in Section 3 there gives the assertion.
This deduction counts exceptional starts **within** each prefix
interval. It does not require the minimum itself to be typical.

[Finite check](../experiments/template_incidence.py): all signed
strings of length eight starting with 1 are tested against every
eligible pair for $16\le x<80$, including a separate check of the
offset-two cancellation.
