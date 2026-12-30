# Factorial pairs on a plane curve

**Status.** Elementary proof draft for review. The coefficients below
can be arbitrarily large. This is useful when a curve is constructed
separately in each small box of indices.

## Lemma

Let $G(U,V)\in\mathbb Q[U,V]$ be nonzero of total degree at most
$K\ge1$. Among $1\le a<n\le X$, $X\ge3$, the pairs with
$$
 G(a!,n!)=0
$$
are contained in at most $2K$ coordinate lines ($a$ or $n$ fixed)
and a set of size $O(K^{15}\log X)$, with an absolute constant.

A line of constant coordinate can contain many points, for instance
when $G=U-6$. Also the strict inequality $a<n$ matters when $G=U-V$.

### 1. Reduction to lines of indices

Write $G$ as a sum of $s\le(K+1)^2$ distinct nonzero monomials
including coefficients. At a zero at least two terms tie for the
least 2-adic valuation. Subtracting their orders gives
$$
 i v_2(a!)+j v_2(n!)=c,\qquad
 0<\max(|i|,|j|)\le K,
$$
where $i,j$ are exponent differences and $c$ is fixed by the two
coefficients. Since $v_2(t!)=t-s_2(t)$ with $s_2$ the binary digit
sum, there are $O(K\log X)$ possible integers $ia+jn$ per pair
of terms. Thus $O(K^5\log X)$ straight lines of indices suffice.
If a coordinate is fixed, the remaining univariate polynomial has
at most $K$ roots unless identically zero. The latter case costs
at most $K$ choices of the fixed coordinate in each direction, by
taking a nonzero coefficient of the polynomial in the other variable.
Here positive factorials are strictly increasing.

### 2. A line with both coordinates varying

Write its integer points as
$a=a_0+pt$, $n=n_0+rt$ with coprime integers $p,r$, $1\le p\le K$,
$1\le |r|\le K$. The allowed integers $t$ form an interval.
For the distinct exponent pairs $(i_l,j_l)$, take
$$
 f_l(t)=(a!)^{i_l}(n!)^{j_l},\qquad 1\le l\le s.
$$
On successive admissible arguments every ratio $f_l(t+1)/f_l(t)$
is rational in $t$, by the factorial recurrence. More explicitly
the ratio for the first factorial is $\prod_{h=1}^p(a+h)$.
For the second use $\prod_{h=1}^r(n+h)$ if $r>0$ and
$1/\prod_{h=0}^{-r-1}(n-h)$ if $r<0$.

For $1\le k\le s$ the normalized consecutive determinant
$$
 C_k(t)=\det\big(f_l(t+h)/f_l(t)\big)_{0\le h<k,\ 1\le l\le k}
$$
is a rational function. In row $h$ clear the denominator, if needed,
by multiplying by $(\prod_{v=0}^{|r|h-1}(n-v))^K$ when $r<0$.
This is positive whenever the $k$ successive indices are admissible.
Each cleared entry has degree at most $2K^2h$.
Thus the numerator so obtained has degree at most $K^2 k^2$.

### 3. Why these determinants are nonzero rational functions

The issue is identity as a function, even if a particular short
interval contains no nonsingular matrix. Use the same rational
recurrences for all sufficiently large positive integer $t$, ignoring
the initial admissibility restrictions. For $r>0$ use the usual
factorials. For $r<0$ the second argument $n$ is eventually negative.
Use the value $(-1)^n/(-n-1)!$ there. The unit step recurrence
$F(n+1)=(n+1)F(n)$ holds when both arguments are negative, so all
the normalized rational functions are unchanged. No recurrence is
needed across zero.

On this infinite tail the columns have pairwise distinct growth in
absolute value, in the sense that the ratio for any two tends to
zero or infinity. Indeed Stirling gives
$$
 \log |f_l(t)|=(i_lp+j_lr)t(\log t-1)
    +(i_lp\log p+j_lr\log|r|)t+O(\log t)
$$
with constants allowed to depend on the line and exponents. For
$p\ne |r|$ the two linear forms separate all exponent pairs.
Otherwise $p=1$ by primitivity. If $r=1$, then $n=a+c$ with $c>0$.
At fixed $i_l+j_l$ the extra factor
$((a+1)\cdots(a+c))^{j_l}$ separates the growth. If $r=-1$, put
$c=a+n>0$. At fixed $i_l-j_l$ the extra absolute factor is
$(a!/(a-c-1)!)^{j_l}$ on the infinite tail. Again distinct $j_l$
have distinct growth. This proves linear independence over constants
on every sufficiently late tail.

Now $C_1=1$. Inductively, if $C_{k-1}$ is a nonzero rational function,
then every sufficiently late consecutive block of $k-1$ rows on the
first $k-1$ columns is invertible. If $C_k$ were identically zero,
one could fit column $k$ by a constant linear combination of the
previous columns on each late block of $k$ rows. Adjacent blocks
overlap in $k-1$ invertible rows, forcing the same coefficients
on the whole tail, a contradiction.

### 4. From consecutive to arbitrary rows

For clarity we record the sign argument. Suppose an ordered real
matrix with $s$ columns has the property that for each $1\le k\le s$
all determinants of $k$ consecutive rows on the first $k$ columns
are nonzero with sign depending only on $k$. Then the same holds
for arbitrary increasing row selections. For one column this is
immediate. Divide each row by its first entry, which has constant
sign. In the resulting matrix, drop the initial ones and take the
forward differences of successive rows. Consecutive determinants on
the first $k-1$ remaining columns equal the normalized consecutive
$k$-row determinants, by subtraction from bottom to top and expansion
in the column of ones. Induction applies. For any increasing selection
of $k$ rows, the same subtraction now gives $k-1$ sums of forward
differences over disjoint successive nonempty intervals. By
multilinearity the determinant is a sum of nonzero determinants
all of the same sign. Undoing the row normalization preserves the
assertion.

Cut the original integer interval at all real roots of all the cleared
numerators, treating integer roots as individual exceptions. There are
$O(K^2 s^3)$ such roots. On each remaining interval every consecutive
minor that fits there has the required fixed sign: both the cleared
denominators and the unnormalized column factors are positive.
Consequently at most $s-1$ rows can annihilate the same nonzero
coefficient vector. This is automatic on shorter intervals.
Counting exceptional arguments too gives $O(K^2 s^4)=O(K^{10})$
zeros per non-coordinate line. Multiplication by the line count
proves the lemma.

[Finite checks](../experiments/factorial_curve_controls.py) test the
normalized matrices, cuts and exceptional slopes. They do not bound
the asymptotic constants.
