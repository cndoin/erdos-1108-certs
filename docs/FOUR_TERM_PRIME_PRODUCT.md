# Four factorials via a product of primes

**Claim.** For $1\le r\le4$, if $\sum_{j=1}^r n_j!$ is powerful with positive integers $m=n_1<\dots<n_r$, then $m\le1000$. This gives an independent check of the [existing cutoff](FOUR_TERM_AND_EXPLICIT_R_FRONTIER.md#3-deterministic-four--five--and-six-term-sieves). The proof combines two published estimates, a paper argument and an integer computation. It has not been formalized in Lean.

## Reusing the same left endpoint

Set $x=m/2$, $Q_j=\sum_{i\le j}n_i!/m!$. Every prime $x<p\le m$ divides $Q_r$ because its valuation in $m!$ is exactly one. For $x<t\le m$ one therefore has
$$
 j=r\quad\text{or}\quad n_{j+1}\ge 2t
 \quad\Longrightarrow\quad
 \prod_{x<p\le t} p\mid Q_j.
$$
Indeed, every omitted quotient contains $2p$ among its factors. This implication works even when some of the **included** terms have index $\ge 2p$. The left endpoint stays at $m/2$ at every step.

Since $1\le Q_j\le j n_j^{n_j-m}$, a prime product exceeding this bound proves both $j<r$ and $n_{j+1}<2t$. Equivalently, test whether $\vartheta(t)-\vartheta(x)>\log Q_j$, where $\vartheta$ sums natural logarithms over primes.

## The range $m\ge10^9$

Write $L=\log x>20$. Use the following constants in $|\vartheta(v)-v|\le Ev$ for all $v\ge x$.

| Range | $E$ | $a$ | $b$ | $c$ |
|---|---|---:|---:|---:|
| $20<L\le100$ | $0.05/L^2$ | 0.020 | 0.150 | 0.360 |
| $100\le L$ | $0.051/L^3$ | 0.104 | 0.216 | 0.450 |

* For the first row use [Dusart, Theorem 4.2 and Corollary 5.5](https://doi.org/10.1007/s11139-016-9839-4). The error holds from $122568683$. There is a prime in $(x,x(1+1/(5000L^2))]$ for $x\ge468991632$. Here $x\ge500000000$, and $1/(5000L^2)\le a/L^3$.
* For the second row use [Broadbent, Kadiri, Lumley, Ng and Wilk, Theorem 1 and Table 15](https://arxiv.org/pdf/2002.11068#page=32), with $k=3$, $X_0=X_1=3\cdot10^{11}$. We round the constant $0.050536$ up to $0.051$.

For $t=x(1+z/L^s)$, the weight divided by $m/L^s$ is at least
$$
 B(z,s)=z/2-(1+z/(2L^s))EL^s.
$$
In row two $B(a,3)>0$, so both rows give the first prime by $t=x(1+a/L^3)$. Apply the product test to $Q_1=1$. This forces $r\ge2$ and $n_2-m<am/L^3$.

Now use the following strict inequalities successively in each row, with $\delta=10^{-5}$.
$$
\begin{aligned}
 B(b,2)&>a(1+2/L)+\delta,\\
 B(c,1)&>b(1+2/L)+\delta,\\
 B(1,0)&>c(1+2/L)+\delta.
\end{aligned}
$$
All the losses are largest at the lower endpoint of the row. The function $L^2/(2e^L)$ decreases here, so $(\log4)L^2/m < 2\cdot21^2/10^9<\delta$. All proposed $t$ lie at or below $m$ and the preceding step gives $\log n_j <\log(2m)<L+2$.

Thus the first inequality exceeds $\log Q_2$ in units of $m/L^2$ and forces $n_3-m<bm/L^2$. The second similarly forces $n_4-m<cm/L$. The last gives $\vartheta(m)-\vartheta(x)>\log Q_4$, a contradiction. The function **constants** in the [verifier](../experiments/four_term_prime_product.py) checks all endpoint inequalities using rational numbers.

## The range $1001\le m\le10^9$

Group consecutive minima $m$ with the same first prime $p_i>m/2$ and write $u$ for the leftmost minimum in the group. The first checked prime has $p_i\le u$. It excludes $r=1$ and forces $n_2\le2p_i-1$.

Given $n_j\le2p_k-1$ with $p_k\le u$, put $d=2p_k-1-u$. Take $h=4$ below $2000001$ and $h=9$ from $2000001$ on, splitting any group crossing this boundary. Since $m/2>4^h$, one has
$$
 Q_j\le4(2m)^d<(m/2)^q,\qquad q=1+\left\lceil(1+1/h)d\right\rceil .
$$
Indeed $2m=4(m/2)$, and $4<(m/2)^{1/h}$. If $p_{i+q-1}\le u$, these $q$ primes give the product test simultaneously for the entire group. Replace $k$ by $i+q-1$. Three successful steps exclude $r=2,3,4$ in succession.

If a step fails, enumerate all $m$ in the group and $m<b<2p_i$. For each pair find the first prime $p$ starting at $p_i$ up to $u$ that does not divide $1+b!/m!$. This excludes $r=2$ and forces $n_3<2p$. Use the largest such prime across the group to restart the last two product tests. In the actual computation the first two primes always suffice for the pair step.

For groups still unresolved, the verifier runs the individual prime test at each pair, triple and quadruple, extending only to indices strictly below twice the witness prime. Every prefix receives a witness. Residues of $n!/m!$ at the first prime are cached for $n<2p_i$ and vanish thereafter. The fallback counts also agree with a local run recomputing every product directly. Products of residues and indices are below $2\cdot10^{18}$ and fit signed 64-bit integers.

| Range | Groups | Groups needing pairs | Pairs in refinement | Groups needing full search | Visits in full search |
|---|---:|---:|---:|---:|---:|
| $1001$ to $2000000$ | 78,404 | 35,415 | 34,895,736 | 1,276 | 189,343,671 |
| $2000001$ to $10^9$ | 26,277,370 | 2,431 | 16,714,828 | 0 | 0 |

The last group needing any refinement ends at $12068785$. No external table of prime gaps is used. With Python 3.10+, NumPy and Numba run from the repository root

~~~sh
NUMBA_BOUNDSCHECK=1 python -B -O experiments/four_term_prime_product.py > /tmp/product.jsonl
diff -u experiments/four_term_prime_product.jsonl /tmp/product.jsonl
~~~

## Consequence for square sums

The [minimum sieve](../experiments/square_windows/square_minimum.md) through $10^8$ already suffices on $m\le1000$. Hence **every** square sum of at most four distinct positive factorials starts at 1 or 4, with no restriction on the other indices. In fact the separate billion run of that sieve and the analytic argument alone give the same conclusion without the grouped calculation.

When $m=4$ the next index must be 5 by the valuation at 3. The two-term root is 12 and the only three-term root is 72 by [the Lean classification](../spectral/README.md). The [unbounded final-index calculation](../experiments/square_windows/unbounded_last.md) reduces the remaining four-term case starting at 4 to $144+b!+d!=y^2$ with $10^8<b<d$. It does not decide this last family.
