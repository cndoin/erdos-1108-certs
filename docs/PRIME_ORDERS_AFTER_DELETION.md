# Prime orders on deleting the largest factorial

Let $F=\sum_{i=1}^r n_i!$ with $1\le m=n_1<\dots<n_r=N$ and $r\ge2$. Put $U=F-N!$. A positive integer is $j$-full if every prime divisor occurs with order at least $j$. In particular, 2-full means powerful, and 1 is $j$-full for every $j$.

**Fixed-cardinality consequence.** For each fixed $r\ge2$ there are only finitely many such sums with **both** $U,F$ powerful and **at least one** of them 3-full. This includes every case with a powerful prefix and a total sum which is a perfect power of exponent at least three. It also includes a powerful total with a 3-full prefix. The prefix may vary.

There is a quantitative restriction on exception primes, even for unbounded $r$. All logarithms are natural.

## The two inequalities checked in Lean

Take $N\ge2000$ and any positive $w$. At primes $p>N$ not dividing $w$, require either

* $U$ is 2-full and $F$ is 3-full at all these primes, or
* $F$ is 2-full and $U$ is 3-full at all these primes.

The same orientation must work at every such prime. Here being $j$-full at $p$ means that the order is zero or at least $j$. This condition is [JointFull](../spectral/TruncatedShift.lean). No restriction is placed on the primes at most $N$.

For **every** adjacent pair $n_i<n_{i+1}$ we have
$$
 (n_{i+1}-n_i)\log N < 41N+29\log w .
$$
Summing from the minimum gives
$$
 (N-m)\log N < (r-1)(41N+29\log w). \tag{1}
$$
See [joint_gap_set and high_power_gaps](../spectral/TruncatedGap.lean) and [joint_span](../spectral/TruncatedSpan.lean). Both allow any finite number of terms. In fact the span inequality can start at any positive member of the prefix with the same right side.

## Consequences for the original problem

If $F$ is powerful, take
$$
 W_{12}(U)=\prod_{\substack{p>N\\v_p(U)\in\{1,2\}}}p .
$$
Then the second orientation applies with $w=W_{12}(U)$. If $F$ is 3-full, one can instead use the first orientation with the smaller product
$$
 W_1(U)=\prod_{\substack{p>N\\v_p(U)=1}}p .
$$
Both products are squarefree. For each applicable choice, (1) gives
$$
 \log w > \frac{(N-m)\log N}{29(r-1)}-\frac{41}{29}N .
$$
For fixed $r$ and powerful $F$, [Brindza and Erdős, Theorem 1, p. 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6600AEB6CBA4CE2449231E9796E82BDC/S1446788700033255a.pdf/div-class-title-on-some-diophantine-problems-involving-powers-and-factorials-div.pdf#page=2) bounds $m$ in terms of $r$. Hence along any unbounded sequence,
$$
 \liminf_{N\to\infty}\frac{\log w}{\log(N!)}\ \ge\ \frac{1}{29(r-1)}.
$$
In particular a powerful sum of $r$ factorials with large maximum must leave substantial prime weight of order 1 or 2 above $N$ in its prefix. For a cube or any higher perfect power, the prefix must have this much weight from **order one alone**.

Taking $w=1$ proves the fixed-cardinality consequence stated above. More explicitly, if $m\le B$ and $w=1$, then
$$
 N<\max(2000,2B+1,\exp(82(r-1))).
$$
Indeed $N\ge2B+1$ would give $N-m>N/2$. One may insert the [existing explicit bound for $B$](FOUR_TERM_AND_EXPLICIT_R_FRONTIER.md#1-explicit-general-r-bound-for-every-number-of-summands) or [1000 for $r\le4$](FOUR_TERM_PRIME_PRODUCT.md). With $m\le N/2$ but $r$ varying, $w=1$ requires $r-1>(\log N)/82$.

## Proof of the inequalities

Write $N!=dA$ and $U=dB$, where $d=\gcd(N!,U)$. We have $B\le A$ by the bound on the sum of all smaller factorials. Choose $(J,C)=(B,A+B)$ or $(A+B,B)$ so that the 3-full condition is on $C$ after removing $d$. Since $d\mid N!$, the orders above $N$ have not changed. Write $M=N\#\,w$ with $N\#$ the primorial. Away from the primes of $M$, the integer $A$ has no prime factors, $J$ has no factors of order 1, and $C$ has no factors of orders 1 or 2.

The [truncated height bound](../spectral/TruncatedHeight.lean) applied to this primitive equation gives
$$
 0.364\log A\le\max\big(\tfrac13\log\max(A,J,C),10\big)+17+0.864\log M .
$$
The key improvement is [divisor_place_truncated](../spectral/DivisorPlace.lean). At a prime of $C$ outside 2 and 3 the local estimate admits the contribution $\min(0,v_p(C)/3-1)$. It vanishes at orders at least 3. The previous estimate charged $2v_p(C)/3$ without using this improvement. The primes of $M$ only need one charge per prime for these low orders, since $A,J,C$ are pairwise coprime.

Now $\max(A,J,C)\le2A$ and $\log(N\#)\le1.388N$, so [joint_factor](../spectral/TruncatedShift.lean) gives
$$
 0.092\log A<3.598N+2.592\log w+82,\qquad N!\mid A U .
$$
At an arbitrary gap $a=n_i<b=n_{i+1}$ split $U=P+T$, where $P$ uses all indices at most $a$. Then $b!\mid T$, even when $T=0$, and $b!\mid N!$. Thus $b!\mid AP$. Since $0<P\le2N^a$, we obtain
$$
 b\log N-N \le \log(b!)\le \log A+\log2+a\log N .
$$
The lower bound follows from $\log(b!)\ge b\log b-b$ and $\log(N/b)\le N/b-1$. Substitution and rounding for $N\ge2000$ give the stated bound on $b-a$. The Lean proof sums this bound by induction on the number of prefix indices remaining.

## Scope

The [spectral replay](../spectral/README.md#reproduction) verifies the inequalities and the implication for a high power and a powerful prefix. The fixed-$r$ finiteness deduction uses the external minimum theorem. [LowOrders.lean](../spectral/LowOrders.lean) verifies the explicit logarithmic lower bounds with $W_1(U)$ and $W_{12}(U)$, written as `lowOrders N 2 U` and `lowOrders N 3 U` respectively. The limiting ratio uses the minimum theorem and Stirling’s formula. Neither a powerful sum nor a high power is known here to force its prefix to be powerful. That distinction is essential for the unrestricted problem.
