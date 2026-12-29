# A power saving at fixed cardinality

**Status.** Analytic draft for independent mathematical review. It
combines the [last-index estimate](UNIFORM_LAST_INDEX.md), the
[third-index bound](THIRD_INDEX.md) and the
[factorial curve lemma](FACTORIAL_CURVE.md). Those proofs and this
one are not Lean certificates.

[Using the spectral bound on the last two indices](PENULTIMATE_COUNT.md) improves the table below, giving polylogarithmic bounds for triples. Sections 1 and 2 here supply the determinant used there.

## Results

Fix $r\ge3$. Write $F(S)=\sum_{i\in S}i!$ for
$S\subseteq[1,X]$, $|S|=r$. For each $\epsilon>0$ the following are
proposed upper bounds, with constants depending on $r,\epsilon$.

| Condition | Number of sets |
|---|---|
| $F(S)$ is any perfect power, $r=3$ | $O(X^{16/17+\epsilon})$ |
| $F(S)$ is any perfect power, $r\ge4$ | $O(X^{r-2-1/32+\epsilon})$ |
| $F(S)$ is powerful and lies in a specified square class $b y^2$ | $O(X^{r-2-1/17+\epsilon})$ uniformly in $b\ge1$ |

For the **three-term** perfect-power problem, if the middle index is
at least a fixed positive fraction of the largest, the argument in
fact gives a **polylogarithmic** bound. The same holds in one square
class for three-term powerful sums. The bounds still grow with $X$,
and the number of square classes for powerful sums is uncontrolled.

## 1. Two variable indices in a short box

Write $a<n$ for the last two indices. Fix the earlier prefix $P$,
with $c=F(P)$ and $m=\min P$. Choose a prime $\ell\mid m+1$.
Then $v_\ell(c)=h=v_\ell(m!)$ independently of all other prefix digits.
Let $Y\le n<2Y$ and $A\le a<2A$ be dyadic ranges with $A\le Y$ and
$A\ge\sqrt Y$. Consider solutions
$$
                   c+a!+n!=b y^q                         \tag{1}
$$
in one box of consecutive indices of side at most
$1+H$, $H=\lfloor c_m A/\log(2Y)\rfloor$, where $c_m>0$ will
be sufficiently small. Here $q$ is any prime and $b$ any positive
integer, both fixed within the box. We only count $a>\max P$.
Throughout, $Y$ is sufficiently large depending on $m$.

As $v_\ell(a!),v_\ell(n!)>h$, (1) forces
$h=v_\ell(b)+q v_\ell(y)$. Thus $y=\ell^g z$ with $g$ fixed
and $\ell\nmid z$. If $a_0,n_0$ are the two starting indices of
the box, set $u=a!/a_0!$, $v=n!/n_0!$. After division by $\ell^h$,
$$
                 b' z^q = c'+Uu+Vv,                     \tag{2}
$$
where $b'=b/\ell^{v_\ell(b)}$, $c'=c/\ell^h$,
$U=a_0!/\ell^h$, $V=n_0!/\ell^h$. Both $U,V$ are divisible by
$\ell^E$, $E=\lfloor A/\ell\rfloor-h\gg_m A$.
The heights satisfy
$$
 0\le\log u,\log v\le H\log(2Y),\qquad
 0\le\log z\le C Y\log(2Y)
$$
with an absolute $C$, since all indices are below $2Y$.

Split solutions by $z\bmod\ell^2$, at cost at most $\ell^2$.
Within a nonempty class fix one point $(u_*,v_*,z_*)$. In the
$\ell$-adic integers all other points in the class satisfy
$$
 z=z_*\sum_{j\ge0}\binom{1/q}{j}
 \left(\frac{U(u-u_*)+V(v-v_*)}{b' z_*^q}\right)^j .       \tag{3}
$$
Indeed the coefficient $\binom{1/q}{j}$ has order at least $-2j$
from $v_\ell(q)\le1$ and $v_\ell(j!)\le j$. Thus the series converges
and its $q$-th power after division by $z_*$ gives the quotient in
(2). The series divided by $z_*$ is 1 modulo $\ell^2$, as is
$z/z_*$. The $q$-th power map is injective on that neighborhood:
for a unit $1+w$, $v_\ell(w)\ge2$, $w\ne0$, the linear term in
$(1+w)^q-1$ has strictly smaller order than all later terms.
In particular for each $k\ge1$, $z$ agrees modulo
$\ell^{k(E-2)}$ with a polynomial of total degree $<k$ in $u,v$
with $\ell$-integral coefficients. This last assertion holds
coefficientwise for the truncated series.

## 2. The auxiliary determinant

The same argument works in $s=1$ variable when either index is
fixed anywhere in the box. In that case absorb the constant term
of the fixed variable into $c'$ in (2) and delete its zero
difference in (3). Use $\mathbf u$ for the remaining $s=1,2$ variables.
Choose an even integer
$$
 L=2\left\lceil C_m (Y/A)\log(2Y)\right\rceil,\qquad k=L/2 .
$$
Use all columns $\mathbf u^\nu$ and $z\mathbf u^\nu$ for
$|\nu|<L$. Their number is $R=2\binom{L+s-1}{s}$.
Any $R$ rows have integer determinant of absolute value at most
$$
 R!\exp\{R(L H\log(2Y)+C Y\log(2Y))\}.                      \tag{4}
$$
For each $z\mathbf u^\nu$ with $|\nu|<k$ subtract its product
approximation from (3). This is a linear combination over the
$\ell$-adic integers of the first family of columns since
$2(k-1)<L$. Each such modified column is divisible by
$\ell^{k(E-2)}$. Thus a nonzero determinant would have log absolute
value at least
$$
 \binom{k+s-1}{s}k(E-2)\log\ell\ \gg_m R L A .              \tag{5}
$$
The implicit constant can be chosen independent of $c_m,C_m$.
First take $c_m$ small, then $C_m$ large. The three contributions
to the log of (4) divided by $RLA$ are at most
$\log R/(LA)=o(1)$, $c_m$ and $C/(2C_m)$ respectively. Hence all
determinants vanish.

Over $\mathbb Q$ there is a nonzero relation $D(\mathbf u)+zT(\mathbf u)=0$
of degree $<L$ in the base variables for $D,T$. This is automatic
if there are fewer than $R$ points. Eliminating $z$ gives
$$
               b'(-D)^q-(c'+Uu+Vv)T^q=0                  \tag{6}
$$
using the reduced linear form when $s=1$. This polynomial is
nonzero: if both $D,T$ are nonzero, the multiplicities of the
nonconstant linear factor on the two sides differ modulo $q$.
If either is zero it is immediate. Replacing the scaled variables
by the actual factorials divided by their fixed denominators gives
a nonzero rational polynomial of degree at most $K=qL$.

With $s=2$ apply the [curve lemma](FACTORIAL_CURVE.md).
On each of at most $2K$ exceptional coordinate lines use the $s=1$
argument anew, giving at most $K$ points since the remaining factorial
is strictly increasing. This also addresses boxes containing just
one admissible coordinate. Restoring the finitely many residue classes
gives $O_m(K^{15}\log(2Y))$ pairs per box. There are
$O_m((Y/A)\log^2(2Y))$ boxes. Hence the bound for a fixed prefix
and fixed $b,q$ in the two dyadic ranges is
$$
             \ll_m q^{15}(Y/A)^{16}\log^{18}(2Y).           \tag{7}
$$

## 3. Summation

For either condition in the table, $m$ is bounded in terms of $r$
by [Brindza and Erdős, Theorem 1](https://doi.org/10.1017/S1446788700033255).
There are $O_r(Y^{r-3})$ possible prefixes before $a,n$. With the
prefix and $a$ fixed there are $O_r(\log^2(2Y))$ choices of $n$
for fixed $b,q$ by [the single last-index bound, (3)](UNIFORM_LAST_INDEX.md).
We suppress fixed powers of $\log(2Y)$ below using $\widetilde O_r$.
All the powers suppressed are independent of the indices and of $b,q$.

**One square class.** Fix $b$ and take $q=2$. Per prefix, $a\le
Y^{16/17}$ costs $\widetilde O_r(Y^{16/17})$ by the single-index
bound. For larger $a$ we have $Y/A\le 2Y^{1/17}$, so (7) gives
the same estimate, including a logarithmic cost for the dyadic
ranges. Restore prefixes to get the claimed exponent $r-2-1/17$.

**Perfect powers.** Set $b=1$ and take the union over prime $q$.
If $m>1$ then $q$ is bounded in terms of $r$, as proved in
[Section 4 of the last-index note](UNIFORM_LAST_INDEX.md). This gives
the same exponent as for a fixed class. If $m=1$, write $t$ for
the third smallest index. The [third-index estimate](THIRD_INDEX.md)
gives
$$
                       t\ll Y\log^4(2Y)/q .                \tag{8}
$$
When $r=3$ this forces $q\ll\log^4(2Y)$. Thus (7) summed over all
these exponents and the same split at $Y^{16/17}$ give the first
entry in the table. If $a\ge\delta n$ for fixed $\delta>0$ then
$Y/A\le2/\delta$ and (7) gives the polylogarithmic assertion
directly, also for a single square class.

Let $r\ge4$, $m=1$ and $\eta=1/32$.

* For $q>Y^\eta$, the second and third indices both precede $n$ and
  are bounded by (8). There are at most
  $\widetilde O_r(Y^{r-2}/q^2)$ prefixes through the penultimate
  index, since $r-4$ other indices below $n$ remain free. The
  single-index estimate and $\sum_{q>Y^\eta}q^{-2}\ll Y^{-\eta}$
  give $\widetilde O_r(Y^{r-2-\eta})$.
* For $q\le Y^\eta$ the second index occurs strictly before $a$.
  By (8) there are $\widetilde O_r(Y^{r-3}/q)$ prefixes before
  $a,n$. If $a\le Y^{1-\eta}$ use the single-index bound again
  and sum $1/q$, giving $\widetilde O_r(Y^{r-2-\eta})$.
* For the remaining $a$ we have $Y/A\le2Y^\eta$. By (7) the cost is
  $\widetilde O_r(Y^{r-3+16\eta}\sum_{q\le Y^\eta} q^{14})$,
  bounded by $\widetilde O_r(Y^{r-3+31\eta})$ even summing over
  integers. This exponent is $r-2-\eta$.

The bounds are uniform in the dyadic scale. Summing up to $X$
and absorbing logarithms into $X^\epsilon$ proves the table.

## Checks and scope

The [arithmetic controls](../experiments/two_index_controls.py) check
the truncated expansion, determinant divisibility and parameter
balances, including $\ell=q$. The [curve checks](../experiments/factorial_curve_controls.py)
cover the separate argument on lines. No finite test establishes a
bound for all $X$. In particular even the three-term estimate is much
larger than the constant bound that finiteness would require.

[Two Lean lemmas](../lean/AuditAuxiliary.lean) prove the simultaneous
column divisibility step and the resulting determinant vanishing
under a strict height inequality. For the integer version one can
take integer representatives of the approximating coefficients modulo
the prescribed prime power. The expansion and the estimates furnishing
the hypotheses are outside these lemmas. Run
`lake env lean AuditAuxiliary.lean` from the prepared Lean project.
