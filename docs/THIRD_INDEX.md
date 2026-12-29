# A prime-exponent bound from the third index

A [subsequent argument for composite exponents](GROWING_DEGREE.md) sharpens the coefficient bound in Section 2 and uses the spectral result for four terms.

**Status.** Draft for independent review. Only the small-shift case
uses a lower bound for a linear form in logarithms. The interpolation
argument below is given explicitly.

Suppose a sum of at least three distinct factorials has indices
$1<a<t<\cdots$ in the sense that the first three indices are $1,a,t$.
Write $n$ for the maximum, allowing $t=n$. If the sum equals $y^q$
with prime $q$ and integer $y>1$, then
$$
                  q\ll \frac{n}{t}(\log n)^4.                 \tag{1}
$$
The constant is absolute. The tail from $t$ onwards is unrestricted.
In particular three-term sums starting with 1 have prime exponents
$O((\log n)^4)$.

Put $z=a!$, $c=1+z$. We have
$$
 y^q\equiv c\pmod{t!},\qquad q\log y\le\log(2n!)\ll n\log n .
$$
It suffices to treat $q>C_0\log n$ for a sufficiently large absolute
constant $C_0$. In particular $q$ is odd. As $y^q\equiv1\bmod a!$,
the oddness of $y,q$ implies $2^{v_2(a!)}\mid y-1$.
Thus $\log y\gg a$, proving (1) already if $t<6a$.

## 1. Small shift

Fix a sufficiently large constant $B$ as required in Section 3.
If $\log z\le B\log n$ we use
$$
 t\ll v_2(y^q-c)\ll (\log(2q))^2\log y\log c.                \tag{2}
$$
For multiplicatively independent $y,c$, this is
[Bugeaud and Laurent, Théorème 3](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4)
with the two odd rational units $y,c$, exponents $q,1$,
$p=2$, $D=g=1$, $A_1=y$, $A_2=c$ and
$b'=q/\log c+1/\log y$. Both units exceed 1.
For dependent $y,c$, write $y=w^i,c=w^j$ with integer $w>1$ odd
and positive integers $i,j$ (by the proportional prime orders).
Then $k=qi-j>0$, and $v_2(w^k-1)$ is at most
$v_2(w-1)+v_2(w+1)+v_2(k)$ by factoring successive differences of
squares. This is $O(\log c+\log(2qi))$, also sufficient for (2)
since $i\le\log y/\log 2$. The lower bound in (2) follows from
$t!\mid y^q-c$. Substituting the height bound and $q\ll n\log n$
now proves (1).

## 2. Two explicit interpolation forms

Let $\alpha=1/q$. For $l\ge0$ take the $2l+2$ distinct rational
nodes
$$
 S_l=\{0,1,\ldots,l\}\cup\{\alpha,1+\alpha,\ldots,l+\alpha\}.
$$
Group the integer and fractional nodes in
$$
 A_l(X)+B_l(X)(1+X)^\alpha
 = C_l\sum_{\lambda\in S_l}
       \frac{(1+X)^\lambda}{\prod_{\mu\ne\lambda}(\lambda-\mu)},
 \qquad C_l=l!\prod_{h=-l}^l(qh+1),                          \tag{3}
$$
where the inner product uses $\mu\in S_l$. Then $A_l,B_l$ are
integer polynomials of degree at most $l$. Indeed the within-group
denominator up to sign is $i!(l-i)!$ at index $i$, and the cross
denominator is up to sign a subproduct of the $qh+1$ divided by
$q^{l+1}$. For $l\le n$ the coefficients are bounded by
$\exp(O((l+1)\log n))$, since $q\ll n\log n$ and expanding the
integer powers costs at most $2^l$ per term.

By Lagrange interpolation, the sum before multiplication by $C_l$
at coefficient $X^j$ gives the leading coefficient in degree $2l+1$
of the interpolant of $\binom{\lambda}{j}$. It vanishes for
$j\le2l$ and equals $1/(2l+1)!$ for $j=2l+1$.
Also $B_l(0)\ne0$: otherwise $A_l(0)=0$ too, and after division by
$X$ we would have a nonzero linear combination of the $2l$ powers
with nodes $S_{l-1}$ vanishing through degree $2l-1$, impossible
by the invertible evaluation matrix of the binomial basis.
The combination before division is nonzero by the leading
coefficient just calculated. The case $l=0$ follows directly.
Consequently for $k\ge1$
$$
 A_k B_{k-1}-A_{k-1} B_k = c_k X^{2k-1},\qquad c_k\ne0.       \tag{4}
$$
Indeed the left side has degree at most $2k-1$ and exactly this
order at zero by eliminating $(1+X)^\alpha$ in (3).

## 3. Large shift

Now $\log z>B\log n$, $t\ge6a$. Put
$k=\lfloor(t/a-1)/2\rfloor\ge2$, so $k\ge t/(4a)$ and
$z^{2k+1}\mid t!$ by the multinomial coefficient.
Let $M$ be the product of the full prime powers of $z$ at
$p\ne q$ with $q\nmid p-1$. Then
$$
 \log(z/M)
 \le a\log a\left(\frac{1}{q-1}
                 +\frac{1+\log a}{q}\right)
 \le \tfrac18\log z.                                       \tag{5}
$$
For the prime $q$ use $v_q(a!)\le a/(q-1)$. For primes $hq+1$
bound the valuation by $a/(hq)$ and sum over all $h\le a$.
The last inequality follows by taking $C_0$ large and using
$\log(a!)\sim a\log a$ as $a\to\infty$.

For $l=k-1,k$, the integer $A_l(z)+B_l(z)y$ is divisible by
$M^{2l+1}$. To verify this take any $p^e\Vert M$. The coefficients
$\binom{1/q}{j}$ are $p$-integral: among $j$ consecutive factors
$1-iq$, at least $\lfloor j/p^v\rfloor$ are divisible by $p^v$
for each $v\ge1$. Thus the formal binomial series truncated through
degree $2l$ and evaluated at $z$ is a $q$-th root of $1+z$ modulo
$p^{(2l+1)e}$. The root is unique on units since
$p\ne q$ and $q\nmid p-1$. Hence the truncated value agrees with
$y$, and (3) gives the claimed divisibility.

By (4) at least one of these two integers is nonzero. For that $l$,
comparison of sizes gives
$$
 (2l+1)\tfrac78\log z
 \le l\log z+\log y+O((l+1)\log n).
$$
The absolute coefficient estimate in Section 2 allows us to fix
$B$ large enough to absorb the last error into
$(l+1)\log z/4$. Therefore $\log y\gg k\log z\gg t\log a$.
This gives $q\ll n\log n/(t\log a)$ here and finishes (1).

[Finite arithmetic checks](../experiments/third_index_controls.py)
verify the interpolation, the nonzero determinant and the integer
divisibility on test instances. They do not test the external
logarithm theorem or certify asymptotic constants.
