# When the tail is algebraic over the initial groups

**Paper proof for review.** We use the [external truncated height inequality](SCALE_HEIGHT.md#height-input-and-verification-status) in dimension at most $k+1$. The key point is to count the intersection with a graph at the primes of the factorial quotient. This works even if there are polynomial relations among the initial groups.

## 1. Statement

Consider signed sums $F=B_0+\cdots+B_k+C$ of distinct positive-index factorials with minimum $m$, maximum $N\to\infty$, $W=N-m\gg N/\log N$ and $H=\log(N!/m!)\sim W\log N$. The nonempty groups are in increasing order and $k\ge1$ is fixed. In the coordinates $(i-m)/W$, suppose the positions in each initial group converge uniformly to its indicated limit and the **least** position in $C$ converges to $v$, where
$$
                   0=\nu_0<\nu_1<\cdots<\nu_k<v\le1 .
$$
There is no restriction on how many terms the groups contain, or on the other positions of the tail. Put
$$
       x_i=B_i/B_0\quad(1\le i\le k),\qquad
       z=F/B_0,\qquad P(x)=1+\sum_i x_i,\qquad L=|F|/m!.
$$
Suppose
$$
                 \limsup \log\operatorname{rad}(L)/H<v .                \tag{1}
$$

Extract a subsequence generic in an irreducible variety $X$ in the $(x,z)$ torus, and let $V$ be the closure of its projection to the $x$ torus. Then **$X\to V$ is generically finite**. In particular there is a polynomial equation for $z$ with coefficients in the $x_i$, of positive degree and with leading coefficient eventually nonzero. This conclusion holds on every such extraction. The equation may depend on the extraction.

Here generic means eventually outside each fixed proper closed subset. From any infinite sequence we can extract in this way by minimizing the dimension of the closed set containing infinitely many terms. The varieties are geometrically integral by density of rational points in characteristic zero.

When $W\log N/N\to\infty$, condition (1) holds for powerful $|F|$ and $v>1/2$, or for $q$-th powers and $v>1/q$. Indeed primes through $N$ cost $O(N)=o(H)$ and higher primes in $L$ have order at least two or at least $q$, respectively. The radical version itself also applies in the smaller span regime.

## 2. The local approximation

Write $a_1,a_C$ for the least indices in $B_1,C$ and $b_0=B_0/m!$. Use $r_p=\operatorname{ord}_p(a_1!/m!)$, $s_p=\operatorname{ord}_p(a_C!/m!)$ and $t_p=\operatorname{ord}_p(b_0)$. By the group widths and [the factorial quotient estimates](SMALL_RELATIVE_SPAN.md#1-lower-bound-for-the-span),
$$
 \begin{aligned}
   &\log|b_0|=o(H),\qquad \log\operatorname{rad}(N!/m!)=o(H),\\
   &\sum_p |s_p-(v/\nu_1)r_p|\log p=o(H),\qquad
     \sum_p s_p\log p=(v+o(1))H .
 \end{aligned}                                                        \tag{2}
$$
For the comparison use the first-order terms $(a_i-m)/p$ through $W$ with total weighted error $O(W)$, the $o(W)$ difference in the scaled lengths and the $o(H)$ total orders above $W$.

Retain primes with $r_p>t_p$ outside any fixed finite set. The omitted $s_p$ cost $o(H)$ by (2), since $\sum_p t_p\log p=o(H)$ and each fixed $s_p=O(W+\log N)$. At retained primes every $x_i$ has positive order and
$$
       \operatorname{ord}_p(z-P(x))\ge s_p-t_p>0 .
$$
Thus $P(x)$ and $z$ both reduce to 1. In total these primes contribute **at least $(v-o(1))H$ with multiplicity** to the contact between $z$ and $P$. Their distinct log weight is $o(H)$.

The following upper bounds count each prime just once. Write $\operatorname{supp}(u)$ for the primes in the reduced numerator or denominator of a nonzero rational $u$ and take log weight by summing $\log p$.
* The union of the supports of the $x_i$ costs $o(H)$, since dividing each group by the factorial at its start gives an integer of log size $o(H)$.
* The support of $z$ costs at most $\log\operatorname{rad}(L)+o(H)$.

## 3. The graph on a resolution

If the assertion fails, $X=V\times\mathbb G_m$ by dimension. Choose a smooth projective birational model $M$ of $V$ on which each $x_i$ and $P$ maps to the projective line, and the reduced coordinate boundary $B$ of the $x_i$ has simple normal crossings. On $M\times\mathbb P^1$ take the union of the pullback of $B$, the sections $z=0,\infty$, and the graph $z=P$. Resolve this union to a reduced simple normal crossings divisor $D$ on a smooth projective $Y$, using an isomorphism over $P\in\mathbb G_m$. Indeed there the three sections are disjoint and transverse to the pullback of $B$. Let $G$ be the strict transform of the graph.

The sequence lifts generically to $Y$. Its fixed ample heights are $O(H)$ by the rational inverse on a dense open, since $h(x_i),h(z)=O(H)$. Wedge logarithmic differentials of a transcendence basis selected from the $x_i$ with $d\log z$. This gives a **nonzero section of $K_Y+D-G$**. The functions are units off $D-G$ and separability gives nonvanishing at the generic point. Hence
$$
                           h_{K_Y+D}\ge h_G-O(1).
$$
At each retained prime outside a fixed finite set, the reduction lies over $P\in\mathbb G_m$ with $z$ finite. On this open the graph has local equation $z-P$, so its local contribution to $h_G$ is $\operatorname{ord}_p(z-P)\log p$. This follows by spreading out the morphisms and the isomorphism on the indicated open. The remaining local contributions of this effective divisor are bounded below in total by a constant. Section 2 now gives $h_G\ge(v-o(1))H$.

## 4. Canceling the other contacts

Let $J$ be the sum of $\log p$ over primes of reduction into $D$ **outside** the two support lists and the fixed bad set. At each such prime, $x_i$ and $z$ are units. The formula for $P$ is integral, and the image downstairs must lie on the graph since it misses the other boundary components. Hence $P$ reduces to $z$, a unit. We are again on the isomorphism open, so $G$ contributes at least $\log p$ there. These primes are disjoint from the retained primes, where every $x_i$ has positive order.

Consequently the sharper comparison is
$$
 \begin{aligned}
             h_{K_Y+D}&\ge h_G-O(1)\ge (v-o(1))H+J,\\
             N^{(1)}(D)&\le \log\operatorname{rad}(L)+o(H)+J .
 \end{aligned}
$$
The same $J$ occurs on both sides, irrespective of the prime supports of the tail after division by $a_C!$. The truncated height inequality for each fixed positive rational $\epsilon$ now gives $vH\le\log\operatorname{rad}(L)+o(H)$ by genericity and the ample height bound. This contradicts (1).

This argument is specific to a finite number of narrow initial groups. It neither classifies the resulting finite cover nor gives an estimate with a growing dimension. The geometric steps here have not been formalized.
