# Spectral estimates for sums of distinct factorials

This extension proves two fixed-shift finiteness statements, six exact square classifications and necessary inequalities for **arbitrary cardinality**. It leaves both unrestricted questions in [Erdős #1108](https://www.erdosproblems.com/1108) open. The main Lean entry point is [Results.lean](Results.lean). Logs are natural. All new bounds below have no conjectural hypothesis in the final Lean declarations.

## Exact square shifts

The table lists every natural number $n$ for which $n!+c$ is a square, including the checks at $n=0$. When using a row as a factorial prefix, require the added index to be strictly larger than the indices already used.

| $c$ | Prefix of factorial indices | All $n$ | Positive roots | Lean |
|---:|---|---|---|---|
| 1 | 1 | 4, 5, 7 | 5, 11, 71 | `class1`, upstream |
| 9 | 1, 2, 3 | 6 | 27 | `class9` |
| 25 | 1, 4 | 4 | 7 | `class25` |
| 121 | 1, 5 | 6 | 29 | `class121` |
| 144 | 4, 5 | 7 | 72 | `class144` |
| 5041 | 1, 7 | none | — | `class5041` |
| 5184 | 4, 5, 7 | none | — | `class5184` |

The row $c=25$ repeats index 4 and gives no extension by a distinct larger factorial. In particular `four_five_tail` proves

$$
\big(\exists y\in\mathbb N,\ 4!+5!+n!=y^2\big)\quad\Longleftrightarrow\quad n=7.
$$

This closes the square equation left after the [earlier reduction](../lean/Erdos1108Certs/TwoLargePrimeDensity.lean). The reduction of **all** three-term sums with minimum at least 2 to the two possible prefixes uses the project's separate paper and computational results. That reduction is outside the dependency graph of `four_five_tail`.

## Fixed shifts and narrow intervals

For every positive integer $c$, the Lean theorems `square_cutoff` and `powerful_cutoff` give

$$
\begin{aligned}
 n!+c=y^2 &\implies n<\max(10^6,3c+8),\\
 n!+c\text{ powerful} &\implies n<\max(10^{18},3c+8).
\end{aligned}
$$

Powerful means $p^2\mid v$ for each prime $p\mid v$. The second statement covers powers with every exponent at least two simultaneously. The upper bound for powerful numbers is a finiteness result. No search up to $10^{18}$ is asserted.

For $c=u^2$, [RootCutoff.lean](RootCutoff.lean) sharpens the first bound to $n<\max(10^6,6u+8)$. Indeed, $u^2$ divides $(2u)!$. Three copies of this factorial and one $8!$ give the required divisibility. Hence for every $1\le u\le1183893$ one has $n<7103366$.

Let $S$ be a nonempty finite set of indices in $[n,N]$, $n\ge1$, and put $v=c+\sum_{i\in S}i!$. Under $3c+8\le n$, the following bounds apply.

| Condition on $v$ | Threshold | Necessary width |
|---|---|---|
| square | $n\ge10^6$ | $10000N>10001n$ |
| square | $n\ge10^6,\ \log n\ge170$ | $100N>109n$ |
| powerful | $n\ge10^{18}$ | $1000N>1001n$ |
| powerful | $n\ge10^{18},\ \log n\ge220$ | $100N>103n$ |

[Cluster.lean](Cluster.lean) defines the set of **values** with a variable shift satisfying $1\le c\le C$ or $c>0,\ 3c+8\le n$, for an arbitrary fixed $C$. The theorems `square_cluster` and `powerful_cluster` give finiteness for $100N\le109n$ and $100N\le103n$ respectively. There is no restriction on the number of terms in $S$.

## A bound for every split

[ArbitraryShift.lean](ArbitraryShift.lean) removes the upper bound on $c$. Let $n\ge10^6$ and let $Q,c,w$ be positive integers. Suppose every prime of multiplicity one in $n!Q+c$ divides $w$. Then `arbitrary_shift` gives

$$
 (0.092\log n-3.69)n
 < 2.5\log Q+2\log c+1.5\log w.
$$

One may take $w$ to be the product of the primes of multiplicity one. For a powerful sum take $w=1$. For $Q=1$, `powerful_shift` therefore gives $\log c>(0.046\log n-1.845)n$ with **no upper bound on $c$**.

Suppose a powerful factorial sum has a nonempty low part with indices at most $m$ and a nonempty high part with indices in $[n,N]$, where $1\le m<n$ and $n\ge10^6$. Take $c$ equal to the low part and $Q$ equal to the high part divided by $n!$. The elementary bounds $c\le2m!\le 2N^m$ and $Q\le2N^{N-n}$ yield [Cut.lean](Cut.lean)

$$
 (0.092\log n-3.69)n
 < 4.5\log 2 + \big(2m+2.5(N-n)\big)\log N.
$$

When $\log n\ge310$, this implies $4n<100m+125(N-n)$. In particular the largest index $N$ and the penultimate index $m$ satisfy $N<25m$ once $N\ge10^6$ and $\log N\ge310$. This still allows, for instance, the indices $1,a,2a$ for arbitrarily large $a$ as far as these width inequalities alone are concerned. They do not assert that such sums are powerful.

[SmallCardinality.lean](SmallCardinality.lean) also proves $N<1000m$ for $N\ge10^{18}$. Combining this with Bertrand's theorem bounds powerful sums of three terms whose minimum is between 2 and $10^7$. The [large-minimum proof](../docs/SMALL_CARDINALITY_FINITE.md) uses separate published prime estimates.

## Bounds using the exponent itself

[RootHeight.lean](RootHeight.lean), [RootShift.lean](RootShift.lean) and [RootCut.lean](RootCut.lean) give a second estimate using both sides of the cyclic inequality with parameter 4. For $n\ge10^6$, $c,Q>0$, $k\ge2$ and $n!Q+c=y^k$, the theorem **root_shift** gives
$$
 (0.392\log n-3.77)n < 2.035\log Q + 2\log c + 0.93\log y.
$$
In the notation for a split above, **root_cut** replaces the right side by $4.035\log2+(2m+2.035(N-n))\log N+0.93\log y$. In particular, if $m<N$ are the final two indices, $N\ge10^6$ and $\log N\ge310$, **root_penultimate** proves
$$
 379kN < 2000km+930N.
$$
For $k=4,8,24$ this forces respectively $N<14m$, $N<8m$, $N<6m$, without any restriction on the number of terms. For small $k$ keep the earlier powerful bound as well.

In the primitive equation $A+C=J$, use $M=n\#\,Q$. The prime supports of $A$ and $J$ are disjoint. If a prime of $J$ is outside $M$, it cannot divide the removed gcd, so it divides $y$ and occurs at least twice in $J$. The two rates $0.309$ and $0.155$ then give
$$
 0.309\log A +0.155\log J\le\max((\log J)/3,10)+17+
 0.809\log M+0.31\log y+(2/3)\log C.
$$
The global argument and the cases at the primes of $C$ are shared with the parameter 2 proof. The root estimate keeps the cost of the base separate so one can use $k\log y\le\log2+N\log N$ on factorial sums.

## Prime orders after deleting the largest factorial

Write $F=U+N!$, where $U$ contains all terms except the last. If both $F$ and $U$ are powerful, and at least one is 3-full, [TruncatedGap](TruncatedGap.lean) and [TruncatedSpan](TruncatedSpan.lean) give
$$
 g\log N < 41N,\qquad (N-m)\log N < 41(r-1)N
$$
for $N\ge2000$, every consecutive gap $g$, minimum $m$, and $r\ge2$ terms. The Lean statements allow any exceptions at primes up to $N$ and add $29\log w$ to $41N$ when further exceptions divide $w$. See the [deduction for fixed cardinality](../docs/PRIME_ORDERS_AFTER_DELETION.md) and the lower bounds for prime products in the remaining cases.

[LowOrders.lean](LowOrders.lean) defines the squarefree product $W_j$ of all primes $p>N$ with $0<v_p(U)<j$. Without any additional assumption on $U$, **powerful_prefix_weight** proves
$$
 \log W_3>\frac{(N-m)\log N}{29(r-1)}-\frac{41}{29}N
$$
whenever $F$ is powerful. **full_prefix_weight** and **power_prefix_weight** replace $W_3$ by $W_2$ when $F$ is 3-full or is a perfect power of exponent at least three.

[CompletionGap.lean](CompletionGap.lean) compares two different completions agreeing below $n$. Under the same prime order conditions, any gap $g$ in the common part up through $n$ satisfies $g\log N<41N+29\log w+40(N-n)\log N$. The [separation argument](../docs/COMPLETION_SEPARATION.md) deduces a uniform bound on 3-full extensions of a fixed prefix by a single factorial, depending only on the number of terms.

## Two moving indices

[TailContact.lean](TailContact.lean) proves the local prime-power divisibility given a contact identity, a unit and a choice of residue modulo the prime. It also verifies the real inequality and rounding step for the choice of interpolation degree. [The paper argument](../docs/TWO_TAIL_EXPONENTS.md) combines these with the shift bound and a progression estimate to obtain finiteness of $c+a!+b!=y^k$ for fixed positive $c$ and the union over $k\nmid24$. The whole argument is not a Lean theorem.

## Proof structure

[CompletionGcd.lean](CompletionGcd.lean) extracts a lower bound for $d=\gcd(U,n!)$ from two values $0<U<V\le 2N!$ agreeing modulo $n!$. Assume $N\ge 2000$, $1\le n\le N$, $U$ has no simple prime factor above $N$, and the product of primes above $N$ of order 1 or 2 in $V$ has log at most $L$. If $921K\log N\ge898N\log N+966N+648L$ and $n>K$, then $d>2N^{n-K}$.

[CompletionCount.lean](CompletionCount.lean) proves the [all-cardinality count](../docs/EXPONENTIAL_FULL.md). For the same $K$, there are at most $\tau(N!)2^K$ nonempty subsets of $\{1,\ldots,N\}$ whose factorial sum has all large prime factors to order at least two and whose large primes of order two have log product at most $L$. In particular $L=0$ covers all 3-full sums. The final asymptotic estimate for the divisor function is given on paper.

[WeightedPair.lean](WeightedPair.lean) removes the multiplicity hypotheses on both values. [TruncatedHeight.lean](TruncatedHeight.lean) accepts a nonnegative local cost. At a prime outside the support, order 1 in $J$ costs $1/2$ while orders 1 and 2 in $C$ cost $2/3$ and $1/3$. The two orientations average to a log weight of $7/2$ on simple primes and $1$ on double primes after multiplying the height inequality by three and averaging the two input weights.

[WeightedGcd.lean](WeightedGcd.lean) and theorem `weighted_count` in [CompletionCount.lean](CompletionCount.lean) sharpen the earlier count. The threshold becomes $671K\log N\ge648N\log N+966N+250L$ for the combined weight $L$. The resulting exponent for 3-full values is $(648/671)N+O(N/\log N)$.

[BivariateTail.lean](BivariateTail.lean) checks three steps in the [two-variable proof](../docs/BIVARIATE_TAILS.md) for cubes and eighth powers. These are the dimension and size margins from the triangle estimates, divisibility on a weighted set of monomials, and lifting a cleared polynomial contact from a truncated root to the given root. The complete finiteness deduction is a paper argument.

[ComparableTail.lean](ComparableTail.lean) proves the strict dimension margin at every positive growth degree and the prime-order implication with any number of variables. The [graded argument](../docs/COMPARABLE_TAILS.md) also uses a subsequence construction, algebraic nonvanishing, dimension growth and estimates for primes, which remain on paper.

[SlowRatio.lean](SlowRatio.lean) checks the two volume margins and the integer-offset identity separating two tied monomial orders in the [slow-ratio argument](../docs/SLOW_RATIOS.md). The existence of suitable primes is a separate paper argument.

[PowerRange.lean](PowerRange.lean) verifies the two pairs of volume and size inequalities, the choice of adjacent floor values and the order distinction modulo a prime. The [argument for $a\ge N^{39/40}$](../docs/POWER_RANGE.md) uses these alongside analytic and algebraic steps on paper.

[IntegralTop.lean](IntegralTop.lean) checks the exact identity forced by a small integer remainder and the two-order obstruction to a repeated trinomial root. The [uniqueness theorem](../docs/UNIQUE_TOP_SQUARE.md) also uses a real expansion, common-divisor asymptotics and polynomial factorization on paper.

[TopCoefficient.lean](TopCoefficient.lean) derives $2kA\mid(k-1)B^2$ for all $k\ge2$ directly from $h^k=f^{k-1}g$ over integral polynomials with $f(0)=h(0)=A\ne0$, where $B$ is the trailing coefficient of $g-f$. See [the top-digit proof](../docs/TOP_DIGITS.md) for the use of this result.

[DegreeGrid.lean](DegreeGrid.lean) proves the simultaneous integer approximation by a common denominator $q\le Q^r$ via box collisions, the separation of degree sums by divisibility, and equality of integer polynomials from equality at one under these separation bounds. See [the quantitative proof](../docs/QUANTITATIVE_TOP.md) for the factorial estimates that supply the hypotheses.

[EndpointGrid.lean](EndpointGrid.lean) proves the integer separation step for slope determinants summed over prime-power rows. It handles both common nonzero rounding corrections and a first-row determinant large enough to dominate the accumulated rounding errors. The [prime selection argument](../docs/RECIPROCAL_PRIME_GRID.md) supplying the hypotheses is on paper.

[PowerBands.lean](PowerBands.lean) proves the crossing-prime product test for positive sums with a multiplier and arbitrary suffix. The [band argument](../docs/ALL_POWER_BANDS.md) gives the asymptotic prime estimates on paper.

[OuterEdges.lean](OuterEdges.lean) checks the primitive chord and two-edge parity argument, the remaining trinomial width bound and the mixed multiplicity obstruction used in the [five-scale proof](../docs/OUTER_GROUPS.md).

[ResidueRadical.lean](ResidueRadical.lean) proves the upper radical cost and forced divisor used in the [multiple gap estimate](../docs/MULTIPLE_GAPS.md#4-when-the-width-is-comparable-to-nlog-n). These finite divisibilities hold for every positive multiplier $A$ with $AL=y^q$. In the application $A=m!$. They do not require a height inequality.

[PrimitiveDegree.lean](PrimitiveDegree.lean) proves the polynomial degree drop bound and the prime product implication used for [primitive vertex coefficients](../docs/PRIMITIVE_VERTICES.md). The passage from a powerful factorial sum to its primitive vertex coefficients uses the separate geometric argument.

[RowAvoidance.lean](RowAvoidance.lean) verifies the determinant after lowering a point, avoidance of finitely many forbidden copy counts, and the signed integer sum test for [monomial separation](../docs/SPARSE_GAPS.md).

[TieBudget.lean](TieBudget.lean) bounds the number of minimum ties of integer affine functions. This is used in the [linear row bound](../docs/UNIQUE_MINIMUM.md).

[CutRoot.lean](CutRoot.lean) proves uniqueness of a normalized $q$-th root under a ring map with nil kernel when $q$ is invertible. This is the truncation step in the [multi-group formula](../docs/PREFIX_POWERS.md). The geometric arguments and the construction of the weighted series are on paper.

[ThinPair.lean](ThinPair.lean) proves the three unbounded integer implications used to isolate the lowest monomial in [three prime intervals](../docs/THREE_PREFIX.md). The passage from factorials to these implications uses the external height input and the paper argument.

[Cofactor.lean](Cofactor.lean) proves the missing-divisor implication for a normalized string of signed factorial digits given the size of the shifted residue, and the triangular cofactor estimate for any length. See [the arithmetic argument](../docs/TAIL_DIVISORS.md) for the size estimate, prime-order comparison and asymptotic applications.

[ClusterGrid.lean](ClusterGrid.lean) converts a fixed nonzero exceptional polynomial on tuples of values into a uniform cluster bound, then counts words by their shared high digits. The geometric input for [the powerful-sum estimate](../docs/CLUSTER_GRID.md) is separate.

[FreshSimple.lean](FreshSimple.lean) proves two divisibility bounds converting radicals to simple prime products and changing the normalization of [factorial suffixes](../docs/SUFFIX_SUPPORT.md). Both allow an arbitrary finite set of excluded primes.

[OffsetLock.lean](OffsetLock.lean) checks the two finite reductions in [the minimum-index sieve](../docs/OFFSET_SIEVE.md). A prime dividing a shifted index fixes an order under a nonvanishing test, and two such orders bound the exponent by a digit-sum difference.

[BranchOrder.lean](BranchOrder.lean) checks the return time for a one-digit change along a multiplicative orbit and rules out a split at a stabilized prime of the radix. See the separate [fixed-base argument and computation](../docs/BASE_POWERS.md).

[MinimumTwo.lean](MinimumTwo.lean) proves the sharp upper bound 254 on the order at 2 for every positive word with minimum 2. It checks a 119-term witness, and any perfect power at this minimum has exponent at most 253. The [further estimates for even bases](../docs/EVEN_BASE.md) are on paper.

[OffsetDivisor.lean](OffsetDivisor.lean) shows when a prime lost at a shifted factorial forces its predecessor to divide the same explicit quotient for all shifts. The count by distinct divisors and the [asymptotic exponent argument](../docs/OFFSET_DIVISORS.md) have separate verification scopes.

[OddPairs.lean](OddPairs.lean) proves [eight forbidden moduli for odd factorial sums](../docs/ODD_PAIRS.md), their power consequences and the existence of multiples after removing one copy of either prime. It also proves the converse direction of the finite prefix recursion when the terminal factorial is divisible by the modulus.

[Prefix lists](../docs/PREFIX_LIST.md) uses `PrefixList.lean` for the integer covering bound and a bound on the size of a binary code of minimum distance more than half the block length. The analytic prime estimates and the asymptotic consequences are on paper.

[Sparse prefixes](../docs/SPARSE_CODE.md) uses `SparseCode.lean` to reconstruct a deleted digit in a nonempty word with a given residue and to bound the weighted count of an entire residue class. The choice of blocks and the application of the Gafni–Tao theorem are on paper.

[Prescribed initial patterns](../docs/TEMPLATE_INCIDENCE.md) uses `Template.lean` to prove the nonzero divisor condition on signed digits and the count of compatible starts from offset-prime pairs. The short-interval theorem and the asymptotic bounds are on paper.

[Powerful prefixes](../docs/POWERFUL_PREFIXES.md) uses `ModulusSimple.lean` for two divisibilities comparing the order-one primes of an integer and its modulus. The bound on the number of such prefixes uses the external truncated height inequality on paper.

[Prime order completion](../docs/NEXT_ORDER.md) sharpens the range for squares and higher powers, with a sharp threshold for the underlying progression problem. `NextOrder.lean` verifies the two choices of allowed orders and the general divisibilities. The uniform counting argument and the limiting constants are on paper.

[Column sums](../docs/COLUMN_SUMS.md) uses `ColumnSums.lean` for the bound on the number of tuples separated by column totals and for the comparable summands required in a cancellation. The many-row counting proof and the estimates on the real root function are on paper.

[A common factorial divisor](../docs/COMMON_POWER.md) scales the count by the size of the remaining root and treats narrow spans. `CommonPower.lean` verifies the common divisor and q-th power factorizations. The exact-power counting argument is elementary, and the q-full count uses the separate height input.

[Small remaining roots](../docs/SMALL_SCALE.md) treats all remaining scales. `SmallScale.lean` verifies avoidance of signed sums, the diameter inequality and a two-sided bound for the factorial ratio from its recurrence. The asymptotic count is a paper proof.

[Prefixes of large powers](../docs/CROSSING.md) uses `Crossing.lean` to compare Legendre sums, separate primes crossing the same order and extract divisors of nearby integers. The weighted sum over primes and the asymptotic prefix restrictions are on paper.

[Minima for large powers](../docs/NODES.md) uses `Nodes.lean` for all binary evaluations at six complete systems of negative arguments and an identity eliminating the exponent from a shifted divisor. Interpolation and the asymptotic count are on paper.

[Uniform lower bounds on the exponent](../docs/INNER_ORDER.md) uses `InnerOrder.lean` for the recursion in Legendre's formula, the width of each order level and the congruence after removing the first quotient. The counting estimates are on paper.

[One prime list per short word](../docs/WORD_SIEVE.md) uses `MomentEvent.lean` to count large hit sets by incidences and verify the loss from a union over ternary words. Joint cancellation and the resulting bound for all exponents are on paper.

[Local order patterns](../docs/ORDER_PATTERNS.md) uses `OffsetLock.lean` and `OrderPatterns.lean` for the preserved order, avoidance of previous subset patterns and extending products by parity. The analytic bound on arbitrary intervals and progressions is on paper.

[Both sides of a cut](../docs/SPLIT_PRIMES.md) uses `SplitPrimes.lean` to remove a factor supported on excluded primes and to multiply the remaining simple parts of the two sides. The simultaneous prefix and suffix bounds use the external height inequality on paper.

[An inequality for every cut](../docs/CUT_BUDGET.md) uses `CutBudget.lean` to incorporate the square of the common divisor in an order-one estimate. The resulting uniform inequality uses rational abc on paper.

[High orders at a cut](../docs/CUT_THRESHOLD.md) uses `CutThreshold.lean` for two prime-order inequalities and exact threshold coefficients. The passage to 24-full and 48-full totals uses rational abc and the prime number theorem on paper.

[Two powerful parts](../docs/BALANCE.md) uses `Balance.lean` to check the primitive radical inequalities for 13-full sums and twelfth powers, together with the two coefficients after clearing denominators. The finiteness deduction is a paper argument using rational abc.

[MixedCut.lean](MixedCut.lean) checks four local inequalities and the strict lower bounds on the prime weights in the [mixed-order cut argument](../docs/MIXED_CUT.md). The global argument uses rational abc and the prime number theorem on paper.

The starting point is [Florent Tariolle's proof of Erdős #398](https://arxiv.org/abs/2612.26449), using the cyclic spectral height inequality from [OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). We use the [pinned Lean 4.36 port](https://github.com/Tariolle/brocard-ramanujan/tree/064826230832ae3fdbad50cc0b242df1a528839b). The preprint by [Goel on factorial gaps](https://hexagonmath.org/pdf/2612.02373v2) also discusses gaps from powerful numbers. We make no priority claim. Its estimates are not inputs to this proof.

1. **Squares.** Write $K=4c$. If $K^3\mid n!$, coprime square extraction gives $n!Q=Kx(x+1)$ with $x>0$. The divisibility holds when $3c+8\le n$. Each prime of $x(x+1)$ divides $n\#\, Q$, where $n\#$ is the primorial. Each prime of multiplicity one divides $\binom n{\lfloor n/2\rfloor}(n+1)Q$. Applying the upstream estimate in both orientations and keeping the exact multiplier costs gives
   $$(0.392\log n-5.375)n<4\log Q+0.392\log(4c).$$
   These steps are in [ShiftReduction](ShiftReduction.lean), [ShiftOrders](ShiftOrders.lean), [ShiftHeight](ShiftHeight.lean), [ShiftEndpoint](ShiftEndpoint.lean) and [ShiftCore](ShiftCore.lean). [ShiftWidth](ShiftWidth.lean) handles the suffix. For the six explicit shifts, [generate.py](generate.py) emits proofs for $8\le n<10^6$. Each digit certifies $a^2\equiv-(n!+c)\pmod p$, with $p\equiv3\pmod4$ prime and $a\ne0\bmod p$. [ShiftSound](ShiftSound.lean) proves these tests sufficient. [ShiftFinite](ShiftFinite.lean) handles $0\le n<8$ and joins the three ranges.
2. **Powerful successors.** When $c^3\mid n!$, write $A=n!Q/c$. Then $c$ is coprime to $A+1$, so powerfulness of $c(A+1)$ passes to $A+1$. [PowerHeight](PowerHeight.lean) uses $q=2$ in the cyclic inequality. The two rates are $0.364$ and $0$. A prime of multiplicity at least two on the successor side costs nothing. The other side has a rate strictly above $1/3$. [PowerBook](PowerBook.lean), [PowerCore](PowerCore.lean) and [PowerWidth](PowerWidth.lean) make the resulting estimates explicit.
3. **Arbitrary shifts.** Put $d=\gcd(n!Q,c)$, $A=n!Q/d$, $C=c/d$ and $J=A+C$. A prime of multiplicity one in $J$ divides $dw$. A prime of $A$ divides $M=n\#\,Q$. The new [divisor](DivisorPlace.lean) and [unit](UnitPlace.lean) cases allow $C$ to have arbitrary prime orders, including order one at 2. For $D=dw$, [PrimitiveHeight](PrimitiveHeight.lean) proves
   $$0.364\log A\le\max((\log J)/3,10)+17+0.864\log M+0.5\log D+(2/3)\log C.$$
   For $c\le n!Q$ use $J\le2A$. After multiplying by 3, the net coefficient of $\log d$ on the right is $1.5+0.092-2<0$. The case $c>n!Q$ follows from the factorial lower bound alone.

## Reproduction

Use a fresh directory with Git, Python 3.10 or later, and Elan. The full proof is substantially larger than the normal CI job. From the root of this repository run

```sh
git clone https://github.com/Tariolle/brocard-ramanujan.git ../brocard-398
git -C ../brocard-398 checkout --detach 064826230832ae3fdbad50cc0b242df1a528839b
(cd ../brocard-398 && lake exe cache get)
python3 -B spectral/replay.py ../brocard-398 ../proof-1108 -j 4
```

A matching Mathlib checkout and cache may instead be supplied with `--packages /path/to/lean/.lake/packages`. The output directory must be new. The driver validates all dependency revisions, regenerates six certificates, builds the import graph with Lean and compares every axiom list with the standard set. The optional `--plan` flag stops before compilation.

The graph has 860 upstream modules, 252 generated modules and 78 local source modules. The upstream `Challenge` placeholder is excluded. The generated rows use `decide +kernel`. The [recorded audit](axioms.txt) contains 164 entries including the upstream theorem and global inequality. The normal CI job checks the independent arithmetic and conditional implications. Use the full replay to check the spectral inputs and all finite certificates.

See [NOTICE](NOTICE) and [LICENSE](LICENSE) for the adapted files.
