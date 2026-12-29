# Counting powers by sums down columns of factorial digits

**Paper proof for review, without a height input.** The argument uses
the root function as in [Repeated differences](REPEATED_DIFFERENCES.md).
It compares many choices at once, with their leading differing
positions separated. [ColumnSums.lean](../spectral/ColumnSums.lean)
checks two finite steps. The combinatorial extraction and analytic
proof below have not been formalized.

## 1. Result

Fix an integer $d\ge2$. Among subsets of $[1,N]$, the number with
positive factorial sum $F$ satisfying $F=b y^d$ for some integer
$y\ge1$ is
$$
                         \le 2^{(1/(2d)+o_d(1))N}                       \tag{1}
$$
**uniformly in the single prescribed positive integer $b$**.
The same bound holds with $y^d$ replaced by $y^e$ for any $e\ge d$,
counting the union. In particular the exponent for squares decreases
from $5/14$ to $1/4$. This still allows infinitely many powers.

For fixed $d$, (1) also applies if every prime order outside a prescribed
set of $o(N)$ primes is divisible by $d$: the exponents modulo $d$
on the prescribed set give just $d^{o(N)}$ choices of $b$.
The set may include every prime up to $N$. For squares this covers
powerful sums with even orders above $N$, but arbitrary powerful sums
can have odd orders at larger primes.

## 2. The middle digits

Count words of maximum exactly $n$ and let
$$
 X=n!,\quad u=1-1/d,\quad v=(1+u)/2,\quad
 L=\lfloor un\rfloor,\quad M=\lfloor vn\rfloor .
$$
Stirling's formula gives
$$
                     L!=o(X^u),\qquad (M!)^2=o(X^{1+u}).               \tag{2}
$$
Indeed for fixed $0<t<1$ the log of $\lfloor tn\rfloor!/X^t$
is $tn\log t+O_t(\log n)$. Fix the exterior bits at all indices
above $M$. Each sum $F$ lies in $[X,2X]$ for large $n$.

Write $f(z)=(z/b)^{1/d}$. On that interval,
$$
 f'(z)\asymp_d b^{-1/d}X^{-u},\qquad
 -f''(z)\asymp_d b^{-1/d} X^{-1-u}.                                    \tag{3}
$$
Two solutions with the same bits above $L$ have roots at distance
$O_d(L!X^{-u})=o(1)$, since their residual sums below or at $L$
are at most $2L!$. The roots are integers and the factorial digits
are injective, so the words agree.

We will prove that, uniformly in the exterior and $b$, only $2^{o(n)}$
different middle words on $(L,M]$ occur. Suppose instead that along
a sequence of growing $n$ there are at least $2^{\epsilon n}$ of them
for a fixed $\epsilon>0$.

## 3. Extracting rows with separated leading positions

Choose a fixed positive integer $k$ so large that
$k\epsilon/4>\log_2(k+1)$. Read the middle digits from high to low
in a binary tree on the surviving words. A node is heavy if it has
at least $2^{\epsilon n/3}$ leaves. Each leaf is below a first
nonheavy node. Every such node has a heavy parent and fewer than
$2^{\epsilon n/3}$ leaves. Thus there are at least
$2^{2\epsilon n/3}/2$ heavy nodes overall. Some one level has at least
$2^{\epsilon n/2}$ heavy nodes for large $n$. It fixes the digits
in $(J,M]$ for a common $J$.

In the tree of these heavy prefixes alone, descend each time to a
child containing the larger number of prefixes. A branch loses at
most half the current count and a nonbranching step loses nothing.
The resulting reference prefix has at least $\epsilon n/2$ distinct
branching positions. At each, the other child contains a prefix
whose highest difference from the reference is that position.

Take $k$ such positions $p_1,\ldots,p_k$ with pairwise separations
at least $\gamma n$, for example with $\gamma=\epsilon/(10k)$,
by greedy selection. Choose one corresponding prefix at each.
These give $k$ rows, each with at least $2^{\epsilon n/3}$ different
continuations on $(L,J]$. Take one solution $F_*$ with the reference
prefix. Every solution in row $i$ differs from $F_*$ first from the
top at $p_i$, and the direction of this difference is fixed in that
row. In particular all these differences have absolute size between
$p_i!/2$ and $2p_i!$ for large $n$, by factorial dominance. The same
bounds apply to every point on a segment between two solutions in
the row, measured from $F_*$.

## 4. The positions to freeze

Fix a large comparison factor $C>1$ depending only on $k,d$, to be
specified by the inequalities below. Say two positive numbers are
comparable here if their ratio lies in $[1/C,C]$. Remove from the
variable columns $(L,J]$ any $j$ satisfying either condition for
any relevant row:

* $p_i!j!$ is comparable to $n!s!$ for some $1\le s\le L$.
* $p_i!j!$ is comparable to $p_h!\ell!$ for some $h\ne i$ and
  $L<\ell\le J$.

There are $O_{k,d,\epsilon,C}(n/\log n)$ removed positions.
Indeed in either comparison the two fixed indices $p,q$ are separated
by at least $\min(\gamma,1-v)n$. Relabel both sides if needed so that
$p<q$. For $p!j!$ and $q!\ell!$ comparable, the uniform estimate
$\log r!=r\log n+O(n)$ for $0\le r\le n$ gives
$$
                 j-\ell=q-p+O_C(n/\log n).
$$
There are $O_C(n/\log n)$ possible differences $a=j-\ell$, all at
least a fixed positive fraction of $n$. For a given $a$,
$\log j!-\log(j-a)!$ increases by
$\log((j+1)/(j+1-a))$ per step, bounded below by a positive constant.
Only $O_{\gamma,d,C}(1)$ pairs are possible for each $a$.
This counts both projections regardless of relabeling.

Within each row separately, fix the removed columns by taking a most
frequent pattern. For sufficiently large $n$ every row still contains
at least $2^{\epsilon n/4}$ choices. The threshold depends on $k$
and $C$, which stay fixed as $n$ tends to infinity.

## 5. Column totals determine the entire tuple

Choose one remaining solution from each row. Record only the column
totals in $(L,J]$, integers between 0 and $k$. We prove this map is
injective. Suppose two tuples $(F_i)$ and $(F'_i)$ have the same
totals. Write
$$
        D_i=F_i-F'_i,\qquad E=\sum_{i=1}^k D_i .
$$
All digits above $J$ cancel within each row, and those in $(L,J]$
cancel on summing. Thus $E$ is a sum on $[1,L]$ with integer
coefficients bounded in absolute value by $k$, and $|E|\le 2k L!$.
If $E\ne0$ and $s$ is the largest nonzero coefficient index, then
$|E|\asymp_k s!$. For $s>4k$ the lower digits contribute less than
$s!/2$, and for smaller $s$ use integrality and $|E|\ge1$.

Subtract a common linear term in the root function. Exactly,
$$
 \sum_i(f(F_i)-f(F'_i))=f'(F_*)\left(E+\sum_i Z_i\right),
\qquad
 Z_i=D_i\int_0^1
     \frac{f'(F'_i+tD_i)-f'(F_*)}{f'(F_*)}\,dt .
$$
By (3), $|D_i|\le 2M!$, and the shared exterior, the left side
has absolute value
$$
          \ll_{d,k} b^{-1/d}\left(L!X^{-u}+(M!)^2 X^{-1-u}\right)=o(1).
$$
It is an integer, so $E+\sum Z_i=0$ exactly.

If the tuples differ in row $i$, the largest differing index $j_i$
is in $(L,J]$, by uniqueness below $L$. It was not frozen.
Then $|D_i|\asymp j_i!$. Throughout the segment the integrand has
constant sign and absolute value $\asymp_d p_i!/X$, by (3) and
the reference separation in Section 3. Consequently
$$
                      |Z_i|\asymp_d p_i!j_i!/X.                         \tag{4}
$$
In particular each differing row contributes a nonzero term.
In any zero sum of $k+1$ real numbers with a nonzero term, the
largest absolute value is at most $k$ times the second largest.
The Lean lemma `comparable_terms` uses the slightly looser $k+1$.
Choose $C$ larger than $k+1$ times the ratio of the largest upper
constant to the smallest positive lower constant in (4) and in the
estimate for $|E|$. All those constants are independent of the chosen
prefixes and $C$. A comparable pair of terms would now trigger one
of the two removals in Section 4. This is impossible. The tuples
therefore agree.

## 6. Counting

By `column_count`, or just counting the possible column totals,
$$
             2^{k\epsilon n/4}\le (k+1)^{J-L}\le (k+1)^n ,
$$
contradicting the choice of $k$. This proves the middle word estimate.
There are at most $2^{n-M}$ exterior patterns, giving (1) after summing
over $n\le N$. All estimates are uniform in $b\ge1$.

For a variable exponent, use the fixed-exponent proof separately for
$d\le e<2d$. For $e\ge2d$ the spacing argument alone, with cutoff
$\lfloor(1-1/(2d))n\rfloor$, gives $2^{n/(2d)+O(1)}$ possibilities
per exponent, since the derivative is at most $X^{-(1-1/(2d))}$
on the required interval. For $y\ge2$ there are $O(n\log n)$
exponents and $y=1$ contributes at most one word for fixed $b$.

## 7. Checks and limitations

[The finite controls](../experiments/column_sums.py) test the extraction
counts for every nonempty family on four bits, compare integer product
tests with a direct scan, and enumerate two-choice rows on three columns.
At $n=2400$ one of the trial parameter sets removes every variable
column. The proof takes the limit with all comparison constants fixed.
It gives no effective onset and the tests do not certify the proof.
