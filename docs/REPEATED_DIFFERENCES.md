# Repeated differences in the high digits of perfect powers

**Status.** Analytic proof draft for independent review. The finite
checks below have a separate scope. This concerns perfect powers, not
all powerful numbers.

## Statement

Let $P_d(N)$ count subsets of $[1,N]$ whose factorial sum is a
$d$-th power of a nonnegative integer. For each fixed integer $d\ge2$
the proposed bound is
$$
 P_d(N)\le 2^{5N/(7d)+O_d(N/\log N)}.                           \tag{1}
$$
The same estimate holds for the union over **all** exponents $e\ge d$.
For example the leading exponent for squares is $5/14$.

For comparison, [Pineda Montoya, §7, Corollary 7.6](https://hexagonmath.org/pdf/2612.02765v1#page=20)
gives the exponent $1/d+o(1)$ in a more general setting including
translations. Here the positive digits and the unshifted problem fix
the size of every root to within a constant factor when the top index
is fixed. We use this at both the first and the second difference.
No result on heights is used.

## 1. The digit split

First work with words of maximum exactly $n$, so
$X=n!\le F=\sum\epsilon_i i!<2X$. Put
$$
 u=1-1/d,\qquad a=2/(7d),\qquad
 L=\lfloor un\rfloor,\quad M=\lfloor(u+a)n\rfloor,\quad
 V=\lfloor(1-a)n\rfloor.
$$
Use the following consecutive blocks.

| indices | length | role |
|---|---:|---|
| $[1,L]$ | $L$ | residual sum $R$ |
| $(L,M]$ | $A=an+O(1)$ | differences |
| $(M,V]$ | $B=3n/(7d)+O(1)$ | rows |
| $(V,n]$ | $an+O(1)$ | fixed exterior, including $n$ |

For fixed $0<t<1$, Stirling gives
$\log(\lfloor tn\rfloor!)=t\log X+tn\log t+O_t(\log n)$.
In particular
$$
 L!/X^u=o(1),\qquad M! V!/X^{1+u}=o(1),                    \tag{2}
$$
with exponential decay. Each choice of digits above $L$ allows
at most one solution: $0\le R<2L!$ and consecutive $d$-th powers
above $X$ are at distance at least $d X^u$. Also distinct binary
words have distinct sums, since $i!>\sum_{h<i}h!$ for $i\ge2$.
For any two words first differing from the top at a large index $k$,
the absolute difference of their sums lies between $k!/2$ and $2k!$.

## 2. A common integer increment

Fix the exterior. A row specifies the digits in $(M,V]$.
Consider all ordered pairs of distinct solutions in a common row,
allowing the row to vary. Fix the **signed vector** of differences in
$(L,M]$, oriented so its factorial sum $\Delta$ is positive. Let
$j$ be its largest nonzero index. In a pair with roots $x,x+t$,
$$
 (x+t)^d-x^d=\Delta+R'-R,\qquad
 t\asymp_d j!/X^u,\quad t>0.                                 \tag{3}
$$
The estimate uses the actual leading digit at $j$, including all the
lower digits in the error, and the mean value theorem.

Every such pair has the **same** $t$. In fact write $H=F'-F$ and
$f(s)=s^{1/d}$. The increment equals
$H\int_0^1 f'(F+\lambda H)\,d\lambda$. Comparing two pairs,
their $H

## 3. How often can a vector recur?

Take two different pairs with this same signed vector. Their starting
high digits differ, since they determine both endpoints. Order the
starts by size, with roots $x,x+w$ where $w>0$. If $k$ is their largest
differing index, then $L<k\le V$ and $w\asymp_d k!/X^u$.
The mixed difference
$$
 D=(x+w+t)^d-(x+w)^d-(x+t)^d+x^d
   \asymp_d X^{(d-2)/d}wt
   \asymp_d j!k!/X                                         \tag{4}
$$
is strictly positive. The first estimate follows by integrating the
second derivative over the rectangle of sides $w,t$. All four roots
are in $[X^{1/d},(2X)^{1/d}]$.

Above $L$ the two signed differences cancel, even across different
rows. Therefore $D=\sum_{i\le L}c_i i!$ with $|c_i|\le2$. If $s$
is its largest nonzero coefficient index, $D\asymp s!$ with absolute
constants. Indeed $D\le4s!$ and $D\ge s!/6$. For $s\ge5$ the lower digits
cost less than $4(s-1)!$, for $s=4$ at most 18, and for $s\le3$
use $D\ge1$. Also $j!/(2d(2X)^u)\le t\le 2j!/(dX^u)$ and similarly
for $w$ with $k$. Bounding the second derivative in (4) above and
below thus gives $j!k!/(32X)\le D\le8j!k!/X$. In particular
$1/48\le j!k!/(s!X)\le128$. This proves the restriction
$$
 \left|\log k!-\log s!-\log(X/j!)\right|\le C_d.             \tag{5}
$$

For fixed $j$, only $O_d(n/\log n)$ indices $k$ are possible.
To see this, $\log h!=h\log n+O(n)$ uniformly for $0\le h\le n$
(by bounding the sum of $\log(n/i)$ by $n$). Hence
$$
 k-s=n-j+O_d(n/\log n).
$$
There are only $O_d(n/\log n)$ possible integer offsets $b=k-s$,
and all satisfy $b\ge(1-u-a)n/2$ for large $n$. For fixed $b$,
$\log k!-\log(k-b)!$ increases at each step by
$\log((k+1)/(k+1-b))$, bounded below by a positive constant
depending only on $d$ as long as $k+1\le n$.
The interval in (5) thus allows $O_d(1)$ choices per offset.

Project the starting words to those allowed positions $k$.
The projection is injective because any distinct pair of starts has
its largest difference in this set. Each start determines its end.
Consequently **each nonzero signed vector occurs at most**
$$
 K=2^{O_d(n/\log n)}                                         \tag{6}
$$
times per fixed exterior over all rows together. Negating the vector
just reverses the ordered pairs.

## 4. Count short Hamming distances

Let $m_i$ be the number of solutions in row $i$, and $E=\sum_i m_i$.
Within a row the sum of Hamming distances of all ordered pairs in the
$A$ digits is at most $A m_i^2/2$: a coordinate with $h$ ones
contributes $2h(m_i-h)\le m_i^2/2$. At least $m_i^2/(A+1)$ ordered
pairs including the diagonal therefore have distance at most $A/2$,
because each remaining pair has distance at least $(A+1)/2$.

There are at most $\sum_{h\le A/2}\binom Ah 2^h\le2^{3A/2}$
signed vectors of such small support. The zero vector contributes
exactly $E$ pairs. Applying Cauchy and (6) gives
$$
 \frac{E^2}{(A+1)2^B}\le E+K\,2^{3A/2}.
$$
Either $E\le2(A+1)2^B$ or $E^2\le2(A+1)2^B K\,2^{3A/2}$.
Since $B=3A/2+O(1)$, both give $E\le 2^{3n/(7d)+O_d(n/\log n)}$.
Restoring the at most $2^{an+O(1)}$ exteriors proves the asserted
bound at maximum $n$. Summing over $n\le N$ and adding the empty word
proves (1).

## 5. Unbounded exponents

Apply (1) separately to the finitely many $d\le e<2d$. For each
$e\ge2d$ discard the bottom $\lfloor(1-1/(2d))n\rfloor$ digits:
as in (2) their total is smaller than the spacing of consecutive
$e$-th powers above $n!$, uniformly in $e$. Thus at most
$2^{n/(2d)+O(1)}$ words at maximum $n$ are possible per exponent.
For sums exceeding 1 only $O(n\log n)$ exponents occur, since the root
is at least 2. The empty word and the sole word of sum 1 contribute
at most two to the union. This proves the claim.

## Scope

The bound remains exponential. It does not rule out even a single
solution at each sufficiently large maximum, nor does it control the
whole set of powerful numbers. The [finite checks](../experiments/repeated_difference_controls.py)
test the arithmetic and counting steps on small samples and constructed
families. They do not certify the asymptotic argument.s differ by at most $4L!$, each $|H|\le2M!$ and the two
arguments of $f'$ differ by at most $2V!$ throughout, by linear
interpolation of their endpoints. Since $|f'|\le X^{-u}/d$ and
$|f''|\le X^{-1-u}/d$ on $[X,2X]$, the two integer increments differ
by at most
$
 (4L! X + 4M!V!)/(d X^{1+u})=o(1).                         \tag{3a}
$
This uses (2) and is uniform in the exterior, rows and vector. Thus
the increments agree for large $n$.

## 3. How often can a vector recur?

Take two different pairs with this same signed vector. Their starting
high digits differ, since they determine both endpoints. Order the
starts by size, with roots $x,x+w$ where $w>0$. If $k$ is their largest
differing index, then $L<k\le V$ and $w\asymp_d k!/X^u$.
The mixed difference
$$
 D=(x+w+t)^d-(x+w)^d-(x+t)^d+x^d
   \asymp_d X^{(d-2)/d}wt
   \asymp_d j!k!/X                                         \tag{4}
$$
is strictly positive. The first estimate follows by integrating the
second derivative over the rectangle of sides $w,t$. All four roots
are in $[X^{1/d},(2X)^{1/d}]$.

Above $L$ the two signed differences cancel, even across different
rows. Therefore $D=\sum_{i\le L}c_i i!$ with $|c_i|\le2$. If $s$
is its largest nonzero coefficient index, $D\asymp s!$ with absolute
constants. Indeed $D\le4s!$ and for $s\ge8$ the lower digits cost less
than $4(s-1)!$. For $s<8$ use $D\ge1$. This proves the restriction
$$
 \left|\log k!-\log s!-\log(X/j!)\right|\le C_d.             \tag{5}
$$

For fixed $j$, only $O_d(n/\log n)$ indices $k$ are possible.
To see this, $\log h!=h\log n+O(n)$ uniformly for $0\le h\le n$
(by bounding the sum of $\log(n/i)$ by $n$). Hence
$$
 k-s=n-j+O_d(n/\log n).
$$
There are only $O_d(n/\log n)$ possible integer offsets $b=k-s$,
and all satisfy $b\ge(1-u-a)n/2$ for large $n$. For fixed $b$,
$\log k!-\log(k-b)!$ increases at each step by
$\log((k+1)/(k+1-b))$, bounded below by a positive constant
depending only on $d$ as long as $k+1\le n$.
The interval in (5) thus allows $O_d(1)$ choices per offset.

Project the starting words to those allowed positions $k$.
The projection is injective because any distinct pair of starts has
its largest difference in this set. Each start determines its end.
Consequently **each nonzero signed vector occurs at most**
$$
 K=2^{O_d(n/\log n)}                                         \tag{6}
$$
times per fixed exterior over all rows together. Negating the vector
just reverses the ordered pairs.

## 4. Count short Hamming distances

Let $m_i$ be the number of solutions in row $i$, and $E=\sum_i m_i$.
Within a row the sum of Hamming distances of all ordered pairs in the
$A$ digits is at most $A m_i^2/2$: a coordinate with $h$ ones
contributes $2h(m_i-h)\le m_i^2/2$. At least $m_i^2/(A+1)$ ordered
pairs including the diagonal therefore have distance at most $A/2$,
because each remaining pair has distance at least $(A+1)/2$.

There are at most $\sum_{h\le A/2}\binom Ah 2^h\le2^{3A/2}$
signed vectors of such small support. The zero vector contributes
exactly $E$ pairs. Applying Cauchy and (6) gives
$$
 \frac{E^2}{(A+1)2^B}\le E+K\,2^{3A/2}.
$$
Either $E\le2(A+1)2^B$ or $E^2\le2(A+1)2^B K\,2^{3A/2}$.
Since $B=3A/2+O(1)$, both give $E\le 2^{3n/(7d)+O_d(n/\log n)}$.
Restoring the at most $2^{an+O(1)}$ exteriors proves the asserted
bound at maximum $n$. Summing over $n\le N$ and adding the empty word
proves (1).

## 5. Unbounded exponents

Apply (1) separately to the finitely many $d\le e<2d$. For each
$e\ge2d$ discard the bottom $\lfloor(1-1/(2d))n\rfloor$ digits:
as in (2) their total is smaller than the spacing of consecutive
$e$-th powers above $n!$, uniformly in $e$. Thus at most
$2^{n/(2d)+O(1)}$ words at maximum $n$ are possible per exponent.
For sums exceeding 1 only $O(n\log n)$ exponents occur, since the root
is at least 2. The empty word and the sole word of sum 1 contribute
at most two to the union. This proves the claim.

## Scope

The bound remains exponential. It does not rule out even a single
solution at each sufficiently large maximum, nor does it control the
whole set of powerful numbers. The [finite checks](../experiments/repeated_difference_controls.py)
test the arithmetic and counting steps on small samples and constructed
families. They do not certify the asymptotic argument.

## Lean checks

Run `lake env lean AuditDifferences.lean` from the prepared Lean project.
[Seven lemmas](../lean/AuditDifferences.lean) check the square identity,
the projection argument, ordered Hamming distance and short-pair counts,
the diagonal, the row inequality and the short-vector count. The row
inequality takes a set of labels and their multiplicity bound as inputs.
The analytic estimates establishing that bound, and (1) itself, remain
outside this audit.
