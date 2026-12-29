# A second proof of the short-block estimate

**Status.** Analytic note for review. The first two finite identities
are [checked in Lean](../lean/AuditVandermonde.lean). This proof
replaces the simultaneous count of local residue classes at all primes
in [the last-index estimate](UNIFORM_LAST_INDEX.md) with one determinant.
It still needs information at one selected prime and an upper bound
on the root heights.

## 1. A monic polynomial with a common divisor

Let $x_1,\ldots,x_R$ be distinct integers and let $P\in\mathbb Z[T]$
be monic of degree $d\ge2$. Suppose $D\ge1$ divides every $P(x_i)$.
Then, with $S=\sum_{j=0}^{R-1}\lfloor j/d\rfloor$,
$$
 D^S\ \bigm|\ \prod_{i<j}(x_j-x_i),\qquad
 2dS+Rd=R^2+s(d-s),\quad s=R\bmod d.                         \tag{1}
$$
In the Vandermonde determinant replace the column $T^j$ by
$T^{j\bmod d}P(T)^{\lfloor j/d\rfloor}$. The change of basis is
triangular with diagonal entries 1. The new column has a factor
$D^{\lfloor j/d\rfloor}$. The second identity follows by grouping
the indices in full blocks of length $d$ and one final block.
Neither identity requires any control of the discriminant.
Run `lake env lean AuditVandermonde.lean` from the
prepared Lean project to check these two steps.

## 2. Recovering the uniform estimate for factorial sums

Use the notation of [Sections 1–2 of the earlier proof](UNIFORM_LAST_INDEX.md).
In particular $D=Y!/\gcd(Y!,b)$ and $B=\log D$. Select the same
group of $R$ roots in one class at $\ell$ and put
$e=v_\ell(D)$, $h_\ell=\min(e,v_\ell(y_1^q))$. Write
$W=(e-h_\ell)\log\ell$. Apply (1) with $x_i=y_i$,
$P(T)=T^q-y_1^q$, and divisor $D/\ell^e$. All values are divisible
by this divisor because the original sums agree modulo $Y!$.
For $L=\sum_{i\ne j}\log|y_i-y_j|$, the primes other than $\ell$
therefore contribute at least
$$
 (R^2/q-R)(B-e\log\ell).
$$
At $\ell$ each pair agrees to order at least
$e-(1-1/q)h_\ell-\mathbf1_{\ell=q=2}$.
Adding all ordered pairs gives
$$
 L\ge (R^2/q-R)B + R^2(1-1/q)W
       -\mathbf1_{\ell=q=2}R^2\log 2.
$$
Indeed before the possible one-bit loss the unused term is
$R(1-1/q)h_\ell\log\ell\ge0$. This recovers the requisite lower
bound even when the residues are singular at every other prime.
Comparing to the same upper bound $R(R-1)(B+\Delta)/q$ finishes
the short-block proof.

## 3. A consequence for fixed polynomials

For any fixed $P\in\mathbb Z[T]$ of degree $d\ge2$ and fixed nonzero
integer $b$, the same argument gives the following proposed estimate:
$$
 \#\{n\le X:\ P(x)=b\,n!\ \text{for some integer }x\}
       \ll_{P,b}(\log(2X))^3,\qquad X\ge1.                    \tag{2}
$$
This includes the Brocard shift and fixed scaled square shifts.
For context, [Bui, Pratt and Zaharescu, Theorem 1.1](https://arxiv.org/abs/2204.08423)
give an earlier power-saving estimate for this polynomial problem.
We make no priority claim.

If the leading coefficient is $a$, replace $P$ by the monic integral
polynomial $a^{d-1}P(T/a)$, $x$ by $ax$ and $b$ by $a^{d-1}b$.
If the monic polynomial has only one distinct complex root it is
$(T-u)^d$ with $u$ an integer, by rationality and monicity. A prime
in $(n/2,n]$ for large $n$ has order one in $b\,n!$, a contradiction.

Otherwise factor the monic polynomial as $\prod_j F_j^{m_j}$ over
$\mathbb Z$ with distinct monic irreducible factors, so all
$m_j\le d-1$. Fix a prime $\ell$ not dividing the discriminant of
the squarefree polynomial $\prod_j F_j$. Consider solutions with
$n\in[Y,Y+H]$, $0\le H\le c Y/\log(2Y)$, and $Y$ large. Choose one
root for each such $n$ and restrict to one class modulo $\ell$.
There are at most $\ell$ classes. A nonempty class singles out one
factor $F_j$ vanishing simply modulo $\ell$, since the whole product
vanishes and the reduced squarefree polynomial is separable.
With $e=v_\ell(Y!)$, its order is at least $e/m_j$ at each root.
As its divided difference at two such roots is a unit modulo $\ell$,
their difference has order at least $e/(d-1)$.

Put $B=\log Y!$ and $W=e\log\ell\gg_\ell Y$.
For the $R$ distinct selected roots, apply (1) with divisor
$Y!/\ell^e$. Adding the estimate at $\ell$ gives
$$
\begin{aligned}
 L&\ge(R^2/d-R)(B-W)+R(R-1)W/(d-1)\\
  &\ge(R^2/d-R)B+R^2 W/(d(d-1)).
\end{aligned}
$$
Here $L$ is the log of the absolute ordered difference product as
above. Since $P$ is fixed, the root bound
$|x|\ll_{P,b}((Y+H)!)^{1/d}$ follows by dominance of the leading
term at infinity. Thus
$L\le R(R-1)(B+\Delta)/d$ with
$0\le\Delta\le H\log(2Y)+O_{P,b}(1)$. Combining the bounds yields
$$
 R\left(W/(d-1)-\Delta\right)\le(d-1)B
$$
for a nonempty group. Taking $c>0$ sufficiently small in terms of the
fixed data gives $R\ll_{P,b}\log Y$. Restoring the classes and covering
each dyadic range by $O_{P,b}(\log Y)$ such blocks proves (2).

This count does not establish finiteness even for $P(T)=T^2-1$. The
uniformity in the earlier prefix and in the varying coefficient for
factorial sums comes from Section 2, not the fixed-polynomial case.
