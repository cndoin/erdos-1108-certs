# Counting last indices uniformly in the earlier factorials

**Status.** Proof draft for independent review. All logarithms are
natural. The new ingredients here are a weighted count of congruent
root pairs allowing singular residues and a summation over exponents.
The [earlier sign argument](BROCARD_PELL_STRUCTURE.md) treats a fixed
square shift. In this note the shift may vary with the search bound.

## Claims

Let $r\ge2$ be fixed. For $X\ge3$ put
$$
 B_r(X)=
 \begin{cases}
 (\log X)^3 & r=2,\\
 X^{r-2}(\log X)^2 & r\ge3.
 \end{cases}
$$
Among $r$-element subsets of $[1,X]$ the following counts are
$O_r(B_r(X))$:

1. Sums equal to a perfect power of **any** exponent at least two,
   counted in union.
2. Powerful sums in **one prescribed square class** $b y^2$, uniformly
   in the positive squarefree integer $b$, which may depend on $X$.

The second estimate gives a bound multiplied by $J$ for any chosen
list of $J$ square classes. It supplies no bound on the number of
classes required to cover all powerful sums. Both estimates still
allow infinitely many solutions.

## 1. Prime-power classes

Let $q$ be a prime exponent. Suppose integers $y_i>0$ have all
$y_i^q$ congruent modulo $p^e$, with $p$ prime and $e\ge1$.
Write $h=\min(e,v_p(y_i^q))$, independent of $i$.

* If $h=e$, then $v_p(y_i-y_j)\ge e/q$ for distinct roots.
* If $h<e$, put $a=h/q$, $f=e-h$ and $u_i=y_i/p^a$.
  All the $u_i$ are units with equal $q$-th powers modulo $p^f$.
  They split into at most $q$ classes such that two in the same class
  are congruent modulo $p^{f-\delta}$, where $\delta=1$ for $p=q=2$
  and zero otherwise.

Indeed if $p\ne q$, the equation has at most $q$ roots modulo $p$.
For two solutions congruent modulo $p$ the divided difference of
the $q$-th power is a unit, so they agree modulo $p^f$. For odd
$p=q$, all solutions agree modulo $p$. For two distinct such units
the binomial expansion gives
$v_p(u^p-v^p)=1+v_p(u-v)$: the linear term has uniquely least order.
Thus there are at most $p$ lifts modulo $p^f$ from the single class
modulo $p^{f-1}$. For $p=q=2$ the units are odd. Of their sum and
difference one is divisible by 2 exactly once, so any solution is
congruent to a fixed one or its negative modulo $2^{f-1}$. This also
holds for $f=1$ with the trivial modulus.

## 2. A whole short block of possible tails

Fix a prime $\ell$ and a nonnegative integer $h_0$. Let $Y$ be a
large integer, $0\le H\le Y$, $1\le c\le Y!$, $v_\ell(c)\le h_0$.
Fix **any** integer $b\ge1$ and prime $q$. Count sets
$\varnothing\ne T\subseteq[Y,Y+H]$ such that
$$
 c+\sum_{n\in T} n!=b\, y^q.                               \tag{1}
$$
There exists $\gamma_\ell>0$ such that if
$H\le \gamma_\ell(q-1)Y/\log(2Y)$, this count is
$O_{\ell,h_0}(\log Y)$, uniformly in $q,b,c$. We allow an arbitrary
number of terms in this short block.

Suppose there are solutions. Their roots are distinct, by uniqueness
of binary factorial sums. Put
$$
 g=\gcd(Y!,b),\qquad D=Y!/g,\qquad B=\log D,\qquad
 \Delta=\log(3(Y+H)!/Y!).
$$
All $y^q$ agree modulo $D$, by subtracting two equations and cancelling
$g$. Also $q\log y\le B+\Delta$, since the left side of (1) is at
most $3(Y+H)!$ and $b\ge g$. For $p^e\Vert D$ use the preceding
classes and write $h_p=\min(e,v_p(y^q))$. At $\ell$, for large $Y$,
$v_\ell(b)+v_\ell(y^q)=v_\ell(c)\le h_0$. Consequently
$$
 W=(v_\ell(D)-h_\ell)\log\ell
   =(v_\ell(Y!)-v_\ell(c))\log\ell\ \ge\ \lambda_\ell Y,
 \qquad \lambda_\ell=\frac{\log\ell}{2\ell}.
$$
At this prime we may restrict to one class at cost at most $\ell$.
For $q\ne\ell$ the classes are determined modulo $\ell$, and for
$q=\ell$ there are at most $\ell$ classes.

Take the largest such group, with $R$ roots. Consider the log product
of **ordered**, distinct root differences
$L=\sum_{i\ne j}\log |y_i-y_j|$. Then
$$
 (R^2/q-R)B + R^2(1-1/q)W
   -\mathbf1_{q=2} R^2\log 2
 \ \le\ L\ \le\ R(R-1)(B+\Delta)/q .                        \tag{2}
$$
For the lower bound, a prime with $h_p=e$ contributes at least
$R(R-1)e/q$ in valuation. Otherwise every ordered pair contributes
at least $h_p/q$, with $e-h_p-\delta$ extra for pairs in the same
class. The number of the latter is at least $R^2/q-R$ by Cauchy.
Charging the possible loss of one at $p=q=2$ to all $R^2$ pairs,
this gives at least $(R^2/q-R)e$ before that loss. At $\ell$ all
pairs agree, gaining $R^2(1-1/q)(e-h_\ell)$ over that baseline.
Multiply by $\log p$ and add. The upper bound uses the height of the
larger root of each pair.

Rearranging gives
$$
 R\left(W-\frac{\Delta}{q-1}
         -\mathbf1_{q=2}\,2\log2\right)\le B.
$$
Take $\gamma_\ell=\lambda_\ell/4$. Since
$\Delta\le\log 3+H\log(2Y)$, the parenthesis is at least
$\lambda_\ell Y/2$ for large $Y$. Now $B\le Y\log Y$.
Restoring all classes proves the short-block assertion.

An [independent Vandermonde derivation](VANDERMONDE_TAILS.md)
recovers the lower bound in (2) from a common polynomial divisor and
the classes at the selected prime alone. It includes two Lean lemmas.

## 3. Single last indices

For a fixed nonempty prefix $P$ of positive indices put
$c=\sum_{i\in P} i!$, $m=\min P$ and take any prime $\ell\mid m+1$.
Dividing the sum by $m!$ gives 1 modulo $\ell$, so
$v_\ell(c)=v_\ell(m!)$ independently of the rest of the prefix.
For fixed $m$, dyadic $Y$ and fixed $b,q$, the number of
$n\in[Y,2Y)$ above $\max P$ with $c+n!=b y^q$ is
$$
 \ll_m \log Y\left(1+\frac{\log Y}{q-1}\right).              \tag{3}
$$
Partition the admissible interval into consecutive blocks starting at
$Z>\max P$ with length $1+\lfloor\min(Y/2,\gamma_\ell(q-1)Y/
\log(4Y))\rfloor$, truncating the last one. At each start $c<Z!$
and Section 2 applies with base $Z$. The number of blocks is
$O_m(1+\log Y/(q-1))$. All estimates from here on are for sufficiently
large $Y$, with bounded ranges absorbed into constants.

We use [Brindza and Erdős, Theorem 1](https://doi.org/10.1017/S1446788700033255):
for a powerful sum with $r$ terms the minimum $m$ is bounded in terms
of $r$. For a given such $m$ there are $O_r(Y^{r-2})$ choices for the
other prefix indices below $2Y$. Taking $q=2$ in (3) proves claim 2
after summing dyadic intervals. For $r\ge3$ the sum is dominated by
its largest scale. For $r=2$ the sum of squared logarithms is cubic
in $\log X$.

## 4. Summing the prime exponents

Now $b=1$. Every perfect power is a $q$-th power for some prime $q$.
For $m\ge2$ the possible $q$ are bounded in terms of $r$. Otherwise
take a sequence with $q\to\infty$. Pass to a subsequence on which
the minimum is fixed by the cited theorem and each index is either
fixed or tends to infinity. The fixed initial sum is at least 2.
Any one of its prime divisors has a fixed positive valuation also
in the full sum eventually, a contradiction. Thus (3) handles $m\ge2$.

Let $m=1$, $a$ be the second index and $Y\le n<2Y$ the maximum.
For odd prime $q$ we have
$$
 y^q\equiv1\pmod{a!},\qquad
 q\log y\le\log(2(2Y)!)\ll Y\log Y .
$$
In particular $2^{v_2(a!)}\mid y-1$, since $q$ is odd, and $y>1$.
Thus $q\ll Y\log Y/a$.

**Large exponents.** For $q>C\log Y$ with an absolute constant $C$
large enough there is at most one last index per prefix and exponent.
Indeed $y<2^{v_2(Y!)}$ by the height bound. The odd roots are equal
modulo $2^{v_2(Y!)}$ because their $q$-th powers agree there and the
odd power map is injective on odd residues. Hence they are equal as
integers. For $r=2$ we have $a=n\ge Y$, so this range is empty after
increasing $C$. For $r\ge3$ the total number in this range is at most
$$
 \ll_r Y^{r-3}\sum_{2\le a<2Y}\frac{Y\log Y}{a}
 \ll_r Y^{r-2}(\log Y)^2 .                                  \tag{4}
$$

**Smaller exponents.** For primes $19\le q\le C\log Y$ we have
$a\ll Y/q$. This is immediate for $a<\sqrt Y$. Otherwise
$q<a^{1/4}$ for large $Y$. Use primes $\sqrt a<p\le a$. The total
$\sum v_p(a!)\log p$ there is $(1/2+o(1))a\log a$ by Mertens'
prime sum and $\sum_{p\le a}\log p=O(a)$. The primes congruent to
1 modulo $q$ contribute at most
$$
 a\sum_{\substack{\sqrt a<p\le a\\p\equiv1\bmod q}}\frac{\log p}{p}
 \le \frac{4a}{q-1}\left(1+\tfrac12\log a\right).
$$
Indeed the [Brun–Titchmarsh inequality](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1024.pdf#page=6)
gives $\pi(t;q,1)\le4t/((q-1)\log t)$ for $\sqrt a\le t\le a$.
Apply partial summation to $(\log t)/t$, dropping the negative
endpoint. For all remaining primes the power map is injective on
units modulo $p^{v_p(a!)}$ since $p>q$ and $q\nmid p-1$.
Thus $\log(y-1)\ge a\log a/4$ eventually. The height bound proves
$a\ll Y/q$.

For $r=2$ this bounds $q$ by an absolute constant. For $r\ge3$,
there are consequently $O_r(Y^{r-2}/q)$ possible prefixes per such
$q$. This estimate holds trivially also for $q<19$. By (3) their
total contribution on this dyadic interval is
$$
 \ll_r Y^{r-2}(\log Y)^2
      \sum_{2\le q\le C\log Y}\frac{1}{q(q-1)}
 \ll_r Y^{r-2}(\log Y)^2 .
$$
We used $q\le C\log Y$ to absorb the first term of (3). Together
with (4) and the same dyadic summation as in Section 3, this proves
claim 1.

## Verification boundary

[Exact arithmetic controls](../experiments/tail_pair_controls.py)
exercise the local classes and the ordered-pair inequality including
singular inputs. The estimates using prime distributions and the
asymptotic conclusions require mathematical review.
