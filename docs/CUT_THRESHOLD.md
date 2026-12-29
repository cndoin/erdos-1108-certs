# When a high-order sum is cut into two parts

**Paper proof for review using the [rational abc input](MULTIPLE_GAPS.md#2-the-higher-abc-input).**
The [cut divisibility](../spectral/CutBudget.lean), the
[two local inequalities and both exact coefficients](../spectral/CutThreshold.lean)
are checked in Lean. The prime number theorem and the use of abc
below are on paper.

[Counting the primitive radical](BALANCE.md) subsequently strengthens the first conclusion to 13-full totals and twelfth powers. The 48-full assertion here avoids a term for small primes of the upper block.

## 1. Results

Call a positive integer $q$-full if every positive prime order is at
least $q$. Thus 2-full means powerful. For a positive binary factorial
sum $F$ of maximum $N$, take **any** cut between consecutive selected
indices, with both sides nonempty. Let $A$ be the lower sum, $B$
the upper sum and $n$ the first index in the upper sum.

* Only finitely many **24-full** sums have even one such cut with
  both $A,B$ powerful.
* At every cut of a **48-full** sum with $N$ sufficiently large,
  some prime $p>n$ not dividing $F$ occurs exactly once in $AB$.
  In particular, deleting $N!$ leaves a sum having a prime of order
  one **above $N$**, provided the remaining sum is nonempty.

There is no cardinality bound. The stronger quantitative conclusion
below controls how much simple prime weight is needed at each cut.
The results cover perfect powers of the indicated exponents or higher.
They allow high powers whose cuts meet these necessary conditions.

## 2. Quantitative statement

Write
$$
 M=n!,\quad g=\gcd(F,M),\quad
 V=\log(F/g),\quad T=\log(M/g),\quad
 W=V-T=\log(F/M),\quad G=\log(MF/(AB)).
$$
Here $W\ge0$, $G>0$ since $A<M$. Let $P$ be the product of primes
above $n$ not dividing $F$ of order one in $AB$. Put
$$
        J=\prod_{\substack{v_p(M)=1,\ p\nmid F\\v_p(B)=1}}p .
$$
For sufficiently large $N$, uniformly at every cut,
$$
\begin{array}{ll}
 F\text{ 24-full}: & \log(PJ)\ \ge\ G+0.74W+(n+V)/2000,\\
 F\text{ 48-full}: & \log P\ \ge\ G+0.74W+(n+V)/200000 .
\end{array}                                                             \tag{1}
$$
All primes counted in $P$ or $J$ are simple on one side and absent
on the other. This proves the first two conclusions, using $B=N!$
at the last cut in the second case.

## 3. Using the order-one primes of the modulus

Put $R=\prod_{p>n,\ p\mid F}p$. In the 24-full case let
$$
               D=\prod_{v_p(M)=1,\ p\nmid F}p .
$$
Since $M\mid B$, every prime of $D/J$ occurs at least twice in $B$.
Hence $M'=MD/J$ still divides $B$. It has the same prime support
as $M$ and the same gcd with $F$, since $D$ is coprime to $F$.
Use the [every-cut inequality](CUT_BUDGET.md#1-general-form) with
$M'$. The result for each fixed $\epsilon>0$ is
$$
 \log(PJ)\ge G+\underbrace{V-2\log R+\log D}_{Z}
                -2\vartheta(n)-\epsilon V-O_\epsilon(1),               \tag{2}
$$
where $\vartheta(n)=\sum_{p\le n}\log p$.
In the 48-full case take $D=1$ and replace $J$ by 1 throughout
the argument, applying that inequality directly to $M$.

## 4. Lower bounds for $Z$

Take $(q,t,\beta)=(24,3/4,1)$ or $(48,19/24,0)$ respectively.
For $j\ge1$ put
$$
   f(j)=\min\big(tj+\beta\,{\bf1}_{j=1},\ (1-t)(q-j)_+\big),
                   \qquad f(0)=0.
$$
If $j=v_p(M)$ and $e=v_p(F)$ then
$$
 f(j)+2{\bf1}_{j=0,\ e>0}
 \ \le\ t(j-e)_++(1-t)(e-j)_++\beta{\bf1}_{j=1,\ e=0}.                \tag{3}
$$
Indeed if $e=0$ use the first entry in the minimum. For $e\ge q$
use the second if $j>0$, or $(1-t)q\ge2$ if $j=0$.
These are `cut_cost` and `bare_cost` after clearing denominators.
Sum against $\log p$ and rearrange to obtain
$$
              Z\ge t W+\sum_{p\le n} f(v_p(M))\log p .
$$
The sum is $(\kappa+o(1))n$ as $n\to\infty$, with
$$
                    \kappa=\sum_{j=1}^{q-1}\frac{f(j)}{j(j+1)} .
$$
In fact for $n>q^2$ the primes of order $1\le j<q$ in $n!$ are
precisely the primes in $(n/(j+1),n/j]$. Apply the prime number
theorem on these finitely many intervals. The exact values are

| $q$ | $\kappa$ | strict lower bound |
|---|---|---|
| 24 | $14320852153/7138971840$ | $2.006$ |
| 48 | $850045810794635882291/425011817725165262592$ | $2.00005$ |

The table is evaluated by `cut_threshold` and `bare_threshold`
using integer arithmetic including all denominator checks.
The strict margin in the second row is small.

## 5. Absorbing the error uniformly

Independently $R^q\mid F/g$, so $Z\ge(1-2/q)V$.
Use the convex combination with weight $\lambda$ on this last bound
and $1-\lambda$ on the bound in Section 4. In (2) take

| $q$ | $\lambda$ | $\epsilon$ |
|---|---|---|
| 24 | $1/1000$ | $1/3000$ |
| 48 | $1/100000$ | $1/300000$ |

Then $(1-\lambda)t>0.74$ in both rows. In the first,
$(1-\lambda)\kappa-2>0.004$ and
$\lambda(1-2/q)-\epsilon>1/2000$.
In the second the respective bounds are $0.00003$ and $1/200000$.
The prime number theorem error is $o(n)$ as $n\to\infty$.
Since there is strict slack in both the $n$ and $V$ coefficients,
this proves (1) when $n$ is sufficiently large. For the remaining
bounded $n$, the entire prime sum and $2\vartheta(n)$ are bounded,
while $V\ge\log(N!/n!)\to\infty$. The strict slack on $V$ therefore
suffices uniformly as $N\to\infty$.

[The finite checks](../experiments/cut_threshold.py) test the
modulus enlargement and local inequalities on 137,020 triples and
evaluate the two rational coefficients independently. They also
optimize the same minimum formula over $0\le t\le1-2/q$ by comparing
its breakpoints. With the extra term it stays below two for
$2\le q<24$, and without it for $2\le q<48$. These are limits of
this estimate, not claims about optimal thresholds for factorial sums.
