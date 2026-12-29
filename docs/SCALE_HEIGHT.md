# From distinct limiting scales to primes of order one

**Paper proof for review, with a stated external height input.** We use the geometric argument of Santiago Pineda Montoya, [*Prime orders in sparse factorial expansions and gaps around sums of factorials*, Sections 5 and 6](https://hexagonmath.org/pdf/2612.02765v1#page=11). In particular the use of a torus factor, the boundary calculation and the passage from simple roots to prime orders are due to that work. We give a direct construction of the torus using factorial divisibility. We replace the prime-selection step by [a reciprocal prime power argument](RECIPROCAL_PRIME_GRID.md), use both endpoints separately and allow a positive bottom scale.

## Result

Write $H=\log(N!)$ and
$$
               P_{>N}(F)=\prod_{p>N,\ v_p(F)=1}p.
$$
Fix $k\ge1$ and distinct limits $0\le\lambda_0<\cdots<\lambda_k=1$. Let $F$ be a signed sum of distinct positive-index factorials with largest index $N\to\infty$, whose indices split into nonempty groups $C_i$ satisfying
$$
                   \max_{m\in C_i}|m/N-\lambda_i|\to0 .
$$
Take any fixed $0<\eta<1$. If the total term count is at most $(1-\eta)\log N/\log\log N$, then subject to the height input below,
$$
 \liminf\frac{\log P_{>N}(F)}{H}\ \ge\
 \begin{cases}
    \max(\lambda_1,1-\lambda_{k-1}) & \lambda_0=0,\\
    1-\lambda_{k-1} & \lambda_0>0 .
 \end{cases}                                                        \tag{1}
$$
The same result holds with the term count replaced by the [initial segment condition](RECIPROCAL_PRIME_GRID.md#a-version-without-a-bound-on-the-number-of-later-terms). Thus an arbitrary number of later terms within each group is possible. For example the initial index in each group may stand alone before a gap of size at least $N^\beta$ for a fixed $\beta>0$, with the group still of diameter $o(N)$.

Both bounds rule out infinitely many powerful absolute values along such sequences. For two groups the lower bound $1-\lambda_0$ is sharp on this scale, since the factorial at the least index divides $F$. Neither one group alone nor a growing number of limiting scales is covered.

**Prior result.** [Pineda Montoya, Theorems 1.1 and 6.1](https://hexagonmath.org/pdf/2612.02765v1#page=15) already gives, with the same height input, finiteness for every fixed number of terms, and the lower bound $\lambda_1$ for $\lambda_0=0$ with term coefficient $13/28-\eta$. In particular the fixed-cardinality finiteness deduction is not a new claim here. The [separate determinant count](PENULTIMATE_COUNT.md) uses no such geometric hypothesis.

## Height input and verification status

We use the following specialization of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L251). For a smooth projective integral variety $M/\mathbb Q$ of dimension at most $k$, a reduced simple normal crossings divisor $D$, an ample bundle $A$ and every positive rational $\epsilon$, outside a proper closed set one has
$$
              h_{K_M+D}(x)\le N^{(1)}(D,x)+\epsilon h_A(x)+O(1)
                   \qquad (x\in M(\mathbb Q)).
$$
The count charges $\log p$ once for each finite prime of reduction into the boundary outside a fixed finite set. We take degree one over $\mathbb Q$, so the discriminant term is zero. See the [external Lean theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65). The linked declaration and its proof are external to the present local audit. We have checked the statement against the use here, without independently replaying that development or formalizing the geometric deductions in this note.

See [the separate height replay](HEIGHT_REPLAY.md) for the source pins, module selection and audit procedure.

## 1. A torus directly from factorials

Suppose (1) fails by a fixed margin along a subsequence. Set $a_i=\min C_i$, $B_i=\sum_{m\in C_i}\epsilon_m m!$, $b_i=B_i/a_0!$, $\mu_i=\lambda_i-\lambda_0$ and $x_i=b_i/b_0$ for $1\le i\le k$. All sums within nonempty groups are nonzero by factorial dominance. We have
$$
      b_i=\frac{a_i!}{a_0!}D_i,\quad
      \log |D_i|=o(H),\quad
      \log |b_i|=(\mu_i+o(1))H,\quad
      \log\operatorname{rad}\left(\prod |b_i|\right)=o(H).
$$
Here $D_i=B_i/a_i!$ is integral, the group width is $o(N)$, and primes through $N$ cost $O(N)$. In particular the denominator $b_0$ has log size $o(H)$.

For every fixed $u\in\mathbb Z^k$ with $u\cdot\mu=0$ the absolute logarithmic height of $x^u$ is $o(H)$. Indeed for $0\le m\le N$ and $p\le N$,
$$
                 \left|v_p(m!)-m/p\right|\le 1+N/(p(p-1)).
$$
The total error against $\log p$ is $O(N)$, using Chebyshev and convergence of $\sum_{n\ge2}\log n/(n(n-1))$. The main combination $\sum u_i(a_i-a_0)=o(N)$ costs $o(H)$ since $\sum_{p\le N}(\log p)/p=O(\log N)$. The factors $D_i$ and $b_0$ also cost $o(H)$. This bounds the sum of the absolute finite orders against $\log p$, hence the rational height.

Let $L=\{u\in\mathbb Z^k:u\cdot\mu=0\}$. Choose an integral basis of $L$ and extend it to a basis of $\mathbb Z^k$, possible by saturation. Write the new monomial coordinates as $(T,Q)$ with $Q$ from $L$ and $T$ the remaining $r$ coordinates. All coordinates of $Q$ have height $o(H)$. The numbers $\ell_j=\lim\log|T_j|/H$ are linearly independent over $\mathbb Q$ by construction. In particular $r\ge1$.

Choose an irreducible closed subvariety $Y$ of the quotient torus of least dimension containing infinitely many of the $Q$ and restrict to these points. They are generic, in the sense of eventually avoiding every fixed proper closed subset. This is also true over $\overline{\mathbb Q}$ by taking conjugates, with geometric irreducibility following from density of rational points. The pairs $(T,Q)$ are generic in
$$
                        Z=\mathbb G_m^r\times Y .
$$
Indeed a nonzero Laurent polynomial on $Z$ can be grouped by $T$-exponents. All nonzero coefficient functions evaluated at $Q$ are eventually nonzero of height $o(H)$, so their absolute values are $\exp(o(H))$. The distinct $T$-exponents have distinct weights given by pairing with $\ell$. The term of largest weight dominates. This replaces the logarithmic Gauss map step for these factorial data.

## 2. Weight carried by simple factors

In $\mathbb Q(Y)[T_1^{\pm1},\ldots,T_r^{\pm1}]$ write
$$
             F_0=1+\sum_{i=1}^k x_i=\prod_j G_j^{m_j}.
$$
Here $x_i$ are Laurent monomials in $(T,Q)$, of strictly increasing positive weights $\mu_i$. Normalize each distinct irreducible to have least term 1 by dividing by a Laurent unit. Least terms multiply, so no unit remains. Let $w_j$ be the greatest weight of $G_j$. Then $w_j>0$ and $\sum m_jw_j=\mu_k$. Put $w=\sum w_j$ and $w_s=\sum_{m_j=1} w_j$.

For arbitrarily large integers $R$ round $R\ell$ coordinatewise to a vector $z\in\mathbb Z^r$. Replace each $T_j$ by $T_j V^{z_j}$. For sufficiently large fixed $R$ all strict weight comparisons in these finitely many polynomials are preserved. Thus $F_0$ becomes a polynomial with exponents $0=e_0<\cdots<e_k$ and $e_i/R\to\mu_i$. Each factor has constant 1 and degree $d_j$ with $d_j/R\to w_j$.

Specialize at a sufficiently late point of our sequence, for this fixed $R$. We obtain $\sum B_i V^{e_i}/B_0$. The [prime-selection result](RECIPROCAL_PRIME_GRID.md) gives at least $e_k-e_{k-1}$ simple roots and, when $\lambda_0=0$, also at least $e_1$. These roots can only come from factors with $m_j=1$. Hence $\sum_{m_j=1}d_j$ is at least the indicated bound. Passing to the limit in $R$ proves that $w_s$ is at least the right side of (1). No estimate uniform in the exponents was used.

## 3. The boundary comparison

Here are details of the geometric transfer following [Pineda Montoya, Section 5, Step 3 and Section 6.2](https://hexagonmath.org/pdf/2612.02765v1#page=17). Let $G=\prod G_j$. Take a smooth projective birational model $M$ of $Z$ resolving the coordinate maps to the product of projective lines in $(T,Q)$, the projection to a projective closure of $Y$ and the map $G:M\to\mathbb P^1$. Let $B$ be the reduced inverse image of the coordinate boundary, $D=G^*(0)$, and $B'=B\cup D_{\rm red}$ as a reduced divisor. Use resolution of singularities and of the union of these divisors so both $B,B'$ have simple normal crossings. The generic sequence lifts on a dense open. Every fixed ample height upstairs is $O(H)$ by evaluating the rational inverse to the coordinate map there.

We have $N^{(1)}(B,x)=o(H)$ by the joint prime support bound. The height input gives $h_{K_M+B}\le o(H)$ along this sequence: take each fixed $\epsilon$ in turn, using genericity. Every top wedge of logarithmic differentials of coordinate functions is a section of $K_M+B$, since these are units off $B$. At least one wedge is nonzero by separability. Thus $h_{K_M+B}\ge-O(1)$, and every prime component of the zero divisor of a nonzero such section has height $o(H)$. This uses additivity and the lower bound for effective divisor heights off their supports.

We claim that $h_{D-(B'-B)}=o(H)$. The difference is effective. Consider a prime component $E$ of it.

* If $E$ does not dominate $Y$, pull back a hypersurface on the projective base containing its image but not the base. This bounds its height by $o(H)$ since $h(Q)=o(H)$.
* Suppose $E$ dominates $Y$ and is not in $B$. Over the generic base, $G$ is squarefree on the torus, so for $D$ to have multiplicity above one here, $E$ must map to codimension at least two in the product. Indeed at a codimension-one center in the smooth product a birational divisorial valuation is the ordinary order there. At a center of codimension at least two the restricted coordinates have transcendence degree at most $\dim M-2$. Their differentials on $E$ have rank at most this number. One transverse direction is insufficient for a nonzero top wedge, so the sections vanish along $E$.
* Suppose $E$ dominates $Y$ and lies in $B$. The order vector $v$ on $T$ is nonzero and all nonzero base functions are units there. The minimum order of the terms of $G$ is at most zero, by its constant term. Since $G$ has a zero along $E$, its minimum terms cancel after dividing by one of them and reducing. This gives a nontrivial Laurent relation over $\mathbb Q(Y)$ among the residues of characters in $v^\perp$. Choose a basis of the character lattice with just one basis element of nonzero order, the others spanning the kernel of $v$. The unit characters together with the base coordinates now have residue transcendence degree at most $\dim M-2$. A top logarithmic wedge has zero residue along $E$: only the one nonunit can supply a logarithmic pole, and the other $\dim M-1$ differentials are dependent on $E$. This means it vanishes there as a section of $K_M+B$.

This proves the claim, since a nonzero top wedge suffices in the last two cases. As $h_D=h(G)+O(1)\ge\log|G|+O(1)=(w+o(1))H$ by the unique greatest terms, it follows that
$$
                          h_{K_M+B'}\ge (w-o(1))H .
$$

## 4. Counting primes once

At our rational points put $G_j=A_j/C_j$ in lowest terms with $C_j>0$. We have $\sum m_j\log C_j=o(H)$. To verify this, substitute $T_i Z_i$ for $T_i$ in the factorization at the point, with independent Laurent variables $Z_i$. At each prime the minimum coefficient valuation is additive in products by reduction modulo that prime after scaling. Every normalized factor has constant 1 and hence nonpositive minimum. The product has minimum at least $-v_p(b_0)$, because its coefficients come from $1,x_i=b_i/b_0$. Evaluation at $Z_i=1$ cannot lower a minimum. Thus the product of the $C_j^{m_j}$ divides $|b_0|$. In particular $\log|A_j|=(w_j+o(1))H$.

Outside finitely many fixed primes, reduction into $B'$ requires a nonunit coordinate or reduction of $G$ to zero. This follows by spreading out the morphisms used to define the two boundaries. Hence the height input for $B'$ yields
$$
       (w-o(1))H\le N^{(1)}(B',x)
              \le \log\operatorname{rad}\left(\prod_j |A_j|\right)+o(H).
$$
Since the sum of log numerators is $(w+o(1))H$, the excess from powers and repeated primes among these numerators is $o(H)$. Primes of total multiplicity at least two contribute at most twice the excess when counted with multiplicity. Primes through $N$ of multiplicity one cost $O(N)$ and the support of $b_0\prod C_j$ costs $o(H)$.

The remaining primes occurring in numerators with $m_j=1$ have log weight $(w_s+o(1))H$. Each is above $N$ and occurs exactly once in
$$
                      F=a_0!\, b_0\prod_j (A_j/C_j)^{m_j}.
$$
This proves (1).

## Consequence for the unrestricted question

Under the height input, an infinite sequence of powerful sums with at most $(1-\eta)\log N/\log\log N$ terms cannot have a finite limiting set of normalized indices with two or more points. Indeed disjoint neighborhoods of those points give the groups above under Hausdorff convergence. The argument allows the one-point limit $\{1\}$ and infinite limiting sets. It also leaves general sums with larger term counts open.

[The vertex argument](SCALE_VERTICES.md) gives further restrictions without a cardinality condition on the groups. It uses the factor weights from Section 4 directly.
