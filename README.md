# Erdős Problem #1108: Lean 4 certificates and exact search

This repository contains partial results on [Erdős Problem #1108](https://www.erdosproblems.com/1108). It studies sums over nonempty finite sets of distinct **positive** factorial indices. Thus the summands are drawn from $1!,2!,\ldots$, with $0!$ excluded. The positive-index convention agrees with [Brindza and Erdős (1991)](https://doi.org/10.1017/S1446788700033255) and the [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1108.lean). The nonempty condition applies to the finite search and classifications here.

The results are infinite-family exclusions, complete Lean classifications at specified finite bounds, and deterministic computations at larger finite bounds. Both global finiteness questions remain open.

## Spectral results in Lean

[The spectral extension](spectral/README.md) proves $4!+5!+n!$ is a square exactly at $n=7$. It classifies six shifts for every natural index and imports Tariolle's classification of $n!+1$. For each fixed positive integer $c$, powerfulness of $n!+c$ forces $n<\max(10^{18},3c+8)$. The corresponding square bound is $n<\max(10^6,3c+8)$.

There is also an estimate for every split of a powerful factorial sum into two nonempty blocks. In particular, once $N\ge10^6$ and $\log N\ge310$, its two largest indices $m<N$ must satisfy $N<25m$. See [the final statements](spectral/Results.lean), [axiom audit](spectral/axioms.txt) and [full replay instructions](spectral/README.md#reproduction). The global finiteness problem still allows widely varying index sets.

Combining the Lean cutoff with the finite sieves [removes the bound on the largest index](experiments/square_windows/unbounded_last.md) in two cases. There are exactly 10 square sums for sets of size at most four with at most one index above $10^8$, and exactly 15 for sets of any size with at most one index above 32. Both classifications use external finite computations.

The [small-cardinality argument](docs/SMALL_CARDINALITY_FINITE.md) combines Lean with two estimates of Dusart. For powerful sums of two terms, or of three terms with minimum at least 2, the largest index is less than $10^{18}$. The argument leaves $1+a!+b!$ open in general.

For an exact $k$-th power the [exponent-dependent Lean inequality](spectral/RootCut.lean) gives $379kN<2000km+930N$ under the same large-index hypotheses. This gives $N<14m$ for fourth powers and $N<8m$ for eighth powers, with no restriction on the number of terms.

[Deleting the largest factorial](docs/PRIME_ORDERS_AFTER_DELETION.md) gives another necessary condition. If the sum and the remaining prefix are both powerful, with one of them 3-full, each adjacent gap $g$ satisfies $g\log N<41N$ for $N\ge2000$. Combining the Lean result with Brindza and Erdős gives finiteness under these extra hypotheses for every fixed number of terms.

[The common-divisor count](docs/EXPONENTIAL_FULL.md) treats every subset size at once. Among nonempty subsets of $[1,N]$ there are at most $2^{(648/671)N+O(N/\log N)}$ sums with all prime divisors above $N$ of multiplicity at least three. Lean proves the finite inequality including the digit encoding, with a weighted version allowing simple and double prime factors. The divisor function estimate is given on paper.

## Research updates for review

[External height inputs](docs/HEIGHT_REPLAY.md#local-result) have a separate Lean 4.34.1 rebuild. Both the truncated height inequality and sharp higher abc passed their [axiom checks](spectral/height-axioms.txt) after compilation of 1,507 OAI modules with cached dependencies. The geometric applications to factorial sums below remain paper arguments.

[Mixed prime orders](docs/MIXED_CUT.md) gives four finiteness results with a powerful lower block. These include a cube total with a 3-full upper block and a 3-full total with a cube upper block. The proof uses rational abc on paper. Lean checks the local inequalities and the four coefficient bounds.

[Two powerful parts](docs/BALANCE.md) lowers the 24-full threshold below to 13-full and includes every perfect power of exponent at least 12. Under the rational abc input, only finitely many such totals have even one cut with both parts powerful. There is no bound on the number of factorials in either part. Lean checks both local inequalities and the two strict coefficient bounds.

[High orders at a cut](docs/CUT_THRESHOLD.md) uses rational abc to show finiteness for 24-full totals with a cut into two powerful blocks. At every cut of a 48-full sum of sufficiently large maximum, a prime above the first upper index occurs exactly once in the product of the two parts. In particular deleting the largest factorial leaves a simple prime above the maximum for every such sum of at least two terms. Four finite bounds are checked in Lean.

[Every cut](docs/CUT_BUDGET.md) uses the rational abc input to force a lower bound on the order-one primes of the product of the two sides, away from the total and the factorial modulus. In particular, fixed positive lower digits eventually admit no powerful completions in $[n,(2-\delta)n]$ for fixed $\delta>0$. The underlying divisibility is checked in Lean.

[Both sides of a cut](docs/SPLIT_PRIMES.md) uses the external height input to give simultaneous lower bounds for primes of order one outside the full sum, with only boundedly many exceptional cuts in any word. A lower bound on the reduced denominator gives boundedly many powerful completions in intervals of length proportional to the first new index. Powerful prefixes with at most $i^{1-\alpha}$ prime divisors through their endpoint $i$ number $O_\alpha(\log(2N))$. Two support identities are in Lean.

[Local order patterns](docs/ORDER_PATTERNS.md) gives an upper Banach density zero bound for minima of sums in any fixed square class, uniform in the position of the interval and in the class. On $[X,2X)$, outside $O(X\exp(-c\sqrt{\log X/\log\log X}))$ minima, every sum has squarefree part of log size at least a positive multiple of $\sqrt{\log X\log\log X}$. Three finite steps are in Lean.

[One prime list per short word](docs/WORD_SIEVE.md) improves the upper bound for possible minima to $O(X\exp(-c\sqrt{\log X/\log\log X}))$ for some $c>0$. This is an unconditional paper proof for all exponents together, even for signed sums. Lean verifies the incidence bound and a numerical inequality paying for every short word.

[Uniform exponent sieve](docs/INNER_ORDER.md) bounds the number of minima $2\le m\le X$ allowing any $k$-th power with $k\ge K\ge 2$ by $O(X^{0.942}+X\log^2(2X)/K)$. This gives a power saving for every fixed $\alpha>0$ when $k\ge m^\alpha$. Lean checks the order recursion, the width of an order level and a residue implication.

[Minima for large powers](docs/NODES.md) gives a power saving for all $k\ge m^{1/4+\eta}$ in union. In particular at most $O(X^{0.942})$ minima $m\le X$ admit a power of exponent at least $m^{0.28}$. Lean checks a table of six prime-power tests and one elimination identity. The interpolation and counting argument are on paper.

[Prefixes of large powers](docs/CROSSING.md) gives an unconditional lower bound $\gg_\eta(\log m)^2/\log\log m$ for the number of terms below $(m+k)!$ when the minimum is $m$ and the exponent satisfies $k\ge m^{1/4+\eta}$. Just the top $O_\eta(k\log\log m/\log m)$ bits below that cut determine all earlier bits. Three prime-order steps are in Lean.

[Small remaining roots](docs/SMALL_SCALE.md) completes the uniform bound for binary sums $Bz^q$ with maximum $n$. For any prescribed $B\ge1$, $q\ge2$, put $R=\max(0,\log(n!/B))/(q\log n)$. There are at most $C_\epsilon 2^{(1/2+\epsilon)R}$ such sums for every $\epsilon>0$. Lean checks the pivot selection inequality, the factorial ratio error bound and the affine diameter bound.

[Removing a common factorial divisor](docs/COMMON_POWER.md) gives sharper rates when the span satisfies $(n-m)\log n/n\to c$. In units of $n/\log n$, the base-two upper exponents are $(c-\log 2)_+/4$ for squares and $(c-1/2)_+/2$ for powerful sums. The first argument is elementary. The second uses the external height inequality. Lean checks two factorizations.

[Sums down columns of factorial digits](docs/COLUMN_SUMS.md) bounds the number of $b y^e$ among the words through $N!$ by $2^{(1/(2d)+o(1))N}$ for $e\ge d\ge2$, uniformly in a prescribed integer $b\ge1$. In particular the exponent for squares is at most $1/4$. The paper proof uses no height input. Two finite steps are in Lean.

[Completing prime orders](docs/NEXT_ORDER.md) extends the prefix bound below to any fixed $c<\log 2$ for squares and $c<7/6$ for powers of any exponent at least three. The thresholds for the corresponding square and 3-full progression counts are sharp. The external height input is used on paper. Lean checks four order calculations.

[Counting powerful prefixes](docs/POWERFUL_PREFIXES.md) bounds their number for one word through $N!$ by $O(\log^2(2N))$. With all bits below $n$ fixed, only boundedly many choices in $[n,n+cn/\log n]$ yield powerful sums for fixed $0<c<1/2$. The paper proof uses the truncated height inequality. Lean verifies two divisibilities.

[Prescribed initial patterns](docs/TEMPLATE_INCIDENCE.md) shows that outside $O_B(X/\log^B X)$ minima $m\in[X,2X)$ the first $\lfloor m^{0.051}\rfloor$ bits of any powerful word must have at least 20 selected positions, 19 omissions and 19 changes. With a logarithmic saving the sparse prefix estimate below also extends to every $\beta<19/20$ for all large $m$. Two finite steps are in Lean.

[Sparse and nearly full prefixes](docs/SPARSE_CODE.md) fixes $m$ and prescribes either $r$ selected or $r$ omitted indices in $(m,2m]$. For every $\beta<13/15$ and $1\le r\le m^\beta$, at most a fraction $m^{-c(\beta)r}$ can extend to a powerful sum. For all $1\le r=o(m)$ the fraction is at most $(5/7+o(1))^r$. These are paper arguments with two coding steps in Lean.

[Counting prefixes by congruences](docs/PREFIX_LIST.md) excludes a set of minima of lower density at least $0.2109$ for all powerful sums. At a fixed large minimum $m$, at most $2^{(1-0.18569+o(1))m}$ prefixes through $2m$ can have a powerful extension. Two finite steps are in Lean.

[Odd sums](docs/ODD_PAIRS.md) obey eight sharp two-prime divisibility exclusions. In particular, no odd powerful sum is a multiple of 15, 21, 35 or 55. Lean checks the obstructions and all sixteen one-prime relaxations, with no bound on the factorial indices.

[Many divisors from one exponent](docs/OFFSET_DIVISORS.md) gives $k\ll_A\sqrt N/(\log(2N))^A$ for every fixed $A>0$ when the base is even. This uses an unconditional paper argument at the minimum, with a stronger estimate there using abc. The two finite divisor steps are checked in Lean.

[Even bases](docs/EVEN_BASE.md) give an effective exponent bound $k\le\max(253,r+1)$ where $r$ is the first prime not dividing the base. At minimum 2, Lean proves that the order at 2 is at most 254 and checks an example attaining 254. A perfect power then has exponent at most 253. The elementary argument for the other even sums is on paper.

[All exponents for 8,795 bases](docs/BASE_POWERS.md#5-removing-the-exponent-bound) covers every composite base through 10,000 and every prime base through 100. Both computations exhausted the residue classes for $k\ge256$ with no exponent ceiling. Direct checks for $2\le k<256$ give [the same 19 pairs](experiments/unbounded_bases_10000.json), all with $k\le7$.

[Fixed bases](docs/BASE_POWERS.md) gives at most $2^{(1+o(1))\log K/\log\log K}$ possible exponents in any interval of $K$ positive integers, for each fixed base $y\ge2$. Two exact computations agree on [19 pairs giving 17 values](experiments/base_powers_10000.json) for $2\le y\le10^4$ and $2\le k\le10^{100}$, with no upper limit imposed on the factorial indices. The largest exponent in that box is 7. Two local steps are checked in Lean.

[The offset sieve](docs/OFFSET_SIEVE.md) bounds the number of minima $m\le X$ that permit any perfect power by $O(X\exp(-c(\log X)^{1/3}))$ for some $c>0$. This unconditional paper argument covers all exponents and all finite signed supports at once. It uses [joint cancellation](docs/DIGIT_CORRELATIONS.md) for a growing set of prime bases in one prescribed progression. Lean handles two finite reductions. The estimate leaves exceptional minima and has no bound on completions at a fixed minimum.

[Deleting low factorials](docs/SUFFIX_SUPPORT.md) leaves at most $O(\log\log(3N))$ powerful suffixes of any one word with maximum $N$. At fixed positive fractions of the log factorial height, all but boundedly many occupied starts leave almost full log weight in order-one primes above $N$ coprime to the original sum. This paper argument uses the same height input and two more integer lemmas in Lean.

[Counting by short intervals](docs/CLUSTER_GRID.md) gives at most $2^{(1/2+o(1))N}$ powerful sums from subsets of $[1,N]$, with no term cap. More generally the exponent is $1/j+o(1)$ for sums whose prime divisors above $N$ all have order at least $j$. The paper proof uses the external truncated height inequality. Two Lean lemmas handle the exceptional polynomial and the count by high digits.

[Separating tied weights](docs/FLOOR_SEPARATION.md) extends the bottom-width obstruction for $q$-th powers to initial positions with at most one independent rational relation. It also applies regardless of the number of relations if the first positive position exceeds $1/(3q)$. The [three-weight proof](docs/THREE_WEIGHTS.md) allows three positive positions with arbitrary rational dependencies and no denominator bound. Two directions suffice for [four positive positions in arithmetic progression](docs/FOUR_PROGRESSION.md). The [endpoint construction](docs/PROGRESSION_ENDPOINTS.md) and a finite check cover real progressions of 3, 4, 6, 8, 12, 14 or 18 positive positions. The [residue criterion](docs/OFFSET_DIRECTION.md) covers arbitrarily many commensurable positions with no denominator bound under a condition on the first omitted weight. A separate finite partition calculation checks every subset on integer grids with target through 64.

[Consecutive tail divisors](docs/TAIL_DIVISORS.md) gives an unconditional width bound for polynomial identities whose terms all have higher weight than the tail's first position. Combined with the height input and the three-group calculation, it forces the bottom width to be at least $(1/18-o(1))(\log N/\log\log N)^2$ in that thin-group setting. A positive constant depending on the positions works for any fixed number of rationally independent initial positive positions. The tail itself has no term limit.

[The cone test](docs/PREFIX_CONE.md) uses nonnegative rational combinations of the initial positions to bound the radical of the sum divided by the least factorial. For powerful sums in the large-span regime, equality at the $1/2$ threshold forces the ratio to the bottom group to be a rational square. For [thin initial groups](docs/THIN_PREFIX.md) with $m=o(N)$, squares require a second positive position at most $3/2$ times the first under the stated cut hypotheses. The same restriction holds for mixed orders with rationally independent positions. For [exactly two positive initial positions](docs/THREE_PREFIX.md), the remaining square case requires $1/4$ and a position in $(1/3,3/8]$, with tail starting by $9/16$. These are paper arguments under the external height input. Lean checks three integer steps.

[Reconstruction from finitely many initial groups](docs/PREFIX_POWERS.md) extends the binomial identity to any fixed number of narrow initial groups and an arbitrary tail. In the large-span regime, if the tail starts at a limiting position strictly above $1/q$, a $q$-th power forces the bottom group itself to have $q$-th power absolute value. The [graph calculation](docs/PREFIX_GRAPH.md) and [finite cover reduction](docs/PREFIX_COVER.md) use the external truncated height inequality and Kawamata's theorem. The paper argument allows rationally dependent positions and has no term cap.

[Two initial groups and an unrestricted tail](docs/TWO_PREFIX_CURVE.md) uses the external higher abc and truncated height inputs. For two narrow initial groups at distinct positions followed by an arbitrary tail starting above the $1/q$ fraction of the span, a $q$-th power forces an exact truncated binomial identity. For powerful sums with $m=o(N)$ and tail starting at a limiting fraction above $1/2$, the combined initial widths must be at least a positive multiple of $N/\log N$. This paper argument needs no term cap or finite limiting set for the tail.

[All gaps in sparse sums](docs/SPARSE_GAPS.md) gives a paper argument for avoiding the exceptional polynomial in higher abc. If the number of terms is $o(\log N/\log\log N)$, every Hausdorff limit of the normalized positions in an unbounded sequence of powerful sums must have measure at least $1/2$ under that input. The corresponding necessary bound for $q$-th powers is $1-1/q$. This allows infinitely many limiting positions with rationally dependent gaps.

[Several Legendre rows](docs/LEGENDRE_HULL.md) uses different prime powers of one prime to separate both outer edges or make every lower edge binomial. For $k+1$ distinct limiting positions on the actual span and $D=\max(1,k-1)$, the term bound $(1-\eta)\log N/(D\log\log N)$ suffices for all roots of the fixed-exponent test polynomial to be simple. The external height argument then gives full simple prime weight for the sum divided by its least factorial. With $D=1$ the weaker endpoint bound already confines powerful sequences with finitely many rescaled positions to spans of order $N/\log N$.

[Primitive vertex coefficients](docs/PRIMITIVE_VERTICES.md) uses the external truncated height inequality. For finitely many limiting positions on the actual span $W$, with $W\log N/N\to\infty$, powerfulness forces the vertex coefficients on every face to be powerful after division by that face's gcd. This yields lower bounds on the widths of pairs of groups without a term limit. A single prime of order one at the primitive leading coefficient also gives a quantitative prime weight bound.

[Adding several gaps](docs/MULTIPLE_GAPS.md) uses the external higher abc inequality. It allows infinitely many limiting positions and arbitrary term counts. When $W\log N/N\to\infty$, gaps whose left endpoints have rationally independent distances from the top can occupy at most half the span for powerful sums, and at most $1/q$ for $q$-th powers. In the exceptional case the proof constrains products of factorials of gap endpoints.

[Small relative span](docs/SMALL_RELATIVE_SPAN.md) uses the external truncated height inequality to study $W=N-m$ with $W\log N/N\to c\in(0,\infty)$. If the positions $(i-m)/W$ converge as a set to finitely many algebraic numbers, no exponent at least three survives asymptotically. With two limiting positions, a square requires $c=\log 2$. These are necessary conditions, and the critical width remains open.

[Required bands above the minimum](docs/ALL_POWER_BANDS.md) gives a paper argument without the geometric height input. For growing minimum $m$, a perfect power of any exponent must have an index at offset between $c_\epsilon D$ and $D$ for every $m^\epsilon\le D\le m^{1-\epsilon}$. In particular the first gap is $m^{o(1)}$, with no restriction on the last index or number of terms.

[Up to five limiting scales](docs/OUTER_GROUPS.md) uses the same external height hypothesis and requires the sparse or initial segment condition only on the two outer groups. There is no term limit on intermediate groups. The argument uses a prescribed residue of a difference of factorial orders and the parity of two lower edges.

[Vertex conditions for arbitrary group sizes](docs/SCALE_VERTICES.md) also uses the external truncated Vojta inequality. With any fixed finite number of distinct limiting scales, a perfect power eventually forces separate powers of the same exponent in both extreme groups. For three scales a powerful sum requires an exact geometric-mean identity. The argument gives a test from the limiting scales alone, without a term bound.

[Primes of order one across several limiting scales](docs/SCALE_HEIGHT.md) applies the following prime selection to factorial sums. **Using the external truncated Vojta inequality**, it rules out unbounded powerful sums under these growth and scale conditions, including a positive lowest scale. The proof and the external dependency have not been formalized together here. Pineda Montoya already obtains fixed-cardinality finiteness under the height input. The unrestricted problem remains open.

[Reciprocal prime powers](docs/RECIPROCAL_PRIME_GRID.md) gives a prime-selection argument for signed sums concentrated at a fixed number of distinct limiting scales. It treats up to $(1-\eta)\log N/\log\log N$ terms, and also a condition allowing arbitrarily many later terms in each group. The paper proof extends the Newton polygon approach in [Pineda Montoya, Lemma 6.2](https://hexagonmath.org/pdf/2612.02765v1#page=15).

[Counting with the penultimate-index bound](docs/PENULTIMATE_COUNT.md) gives $O((\log X)^{19})$ perfect-power triples and $O_r(X^{r-3}(\log X)^{18})$ sets of fixed size $r\ge4$ up to maximum $X$, in union over all exponents. The same bounds hold for powerful sums in any one prescribed square class. This paper argument uses the Lean spectral bound, the determinant method and a summation over exponents.

[Quantitative high-digit uniqueness](docs/QUANTITATIVE_TOP.md) allows the common high interval to shrink to length $N/(\log N)^{\gamma_s}$ for a fixed term bound $s$, with an explicit positive $\gamma_s$. With a fixed fractional gap below the top, the term bound may grow as a small multiple of $\log\log N$. The separation holds for ratios that are rational perfect powers of any exponent. This is a paper proof for review.

* [Top digits determine sparse completions](docs/TOP_DIGITS.md). For fixed $s$ and $0<\eta<1$, among sets with at most $s$ indices and maximum $N$ in a common square class, the digits above $(1-\eta)N$ determine the entire set for large $N$. More generally no ratio of two distinct such completions can be a rational perfect power of any exponent $k\ge2$. The proof uses a signed prefix argument and the first nonzero coefficient of a polynomial difference.

* [Uniqueness at a fixed largest index](docs/UNIQUE_TOP_SQUARE.md). For all sufficiently large $N$ there is at most one perfect-power set with maximum $N$ among all triples and all four-term sets with minimum at least 2 taken together. This paper proof uses an expansion of the product of two roots and a common factorial divisor. It leaves the existence of infinitely many isolated solutions open.

* [Spacing at fixed largest index](docs/SQUARE_SPACING.md). For fixed $c>0$ and sufficiently large $N$, at most five choices of $1\le a<N$ make $c+a!+N!$ a square, and at most two make it a fourth power. The paper proof derives a spacing inequality by comparing the roots modulo primes.

* [Three moving factorials](docs/POWER_RANGE.md). For fixed $c>0$, $c+a!+b!+N!=y^k$ with $a<b<N$, $y\ge2$ and $a\ge N^{39/40}$ has only finitely many tuples with $k\notin\{2,4\}$. The paper proof extends the [slow-ratio argument](docs/SLOW_RATIOS.md) and applies to the four-term problem starting at 1.

* [Fixed numbers of comparable moving factorials](docs/COMPARABLE_TAILS.md). Fix $c,s,C>0$. For $c+n_1!+\dots+n_s!=y^k$ with $n_1<\dots<n_s\le Cn_1$ and $y\ge2$, a paper argument gives finiteness simultaneously outside $k=2,4$. It accounts for polynomial relations among the factorials and gives necessary distributions of signs modulo primes in the remaining cases.

* [Two moving factorials](docs/BIVARIATE_TAILS.md). The paper argument reduces $c+a!+b!=y^k$ for fixed positive $c$ and $y\ge2$ to the exponents 2 and 4, up to finitely many tuples in all other exponents combined. It uses weighted interpolation in both factorials, including a nonvanishing argument for tied monomials.

* [Two completions of a common prefix](docs/COMPLETION_SEPARATION.md). For each fixed $r$ the number of 3-full extensions of an $(r-1)$-term prefix by one factorial is bounded uniformly in the prefix. This gives $O_r(X^{r-2})$ sets with 3-full sum among $r$-subsets of $[1,X]$ for $r\ge2$.

* [Earlier one-variable argument](docs/TWO_TAIL_EXPONENTS.md). For any fixed $c>0$ the paper argument proves finiteness of $c+a!+b!=y^k$ for the union of exponents $k\ge2$ not dividing 24. It uses the spectral theorem and two [Lean interpolation steps](spectral/TailContact.lean).
* [A bound for the full exponent](docs/GROWING_DEGREE.md). For $1+a!+b!+N!=y^k$ it gives $k\le(\log N/\log\log N)^{1+o(1)}$. [Explicit lists](docs/FOUR_TERM_EXPONENTS.md) apply when $a$ grows at least as a fixed positive power of $N$.
* [Independent four-term minimum check](docs/FOUR_TERM_PRIME_PRODUCT.md). A prime-product proof for large minima and a grouped integer calculation through $10^9$ recover the cutoff at 1001. A separate square sieve leaves only the minima 1 and 4 through $10^9$ for any number of terms.

* [A power saving at fixed cardinality](docs/TWO_INDEX_DETERMINANT.md). This proof draft counts all perfect powers together. For three terms it gives $O_\epsilon(X^{16/17+\epsilon})$, and for fixed $r\ge4$ it gives $O_{r,\epsilon}(X^{r-2-1/32+\epsilon})$. See the [factorial curve lemma](docs/FACTORIAL_CURVE.md), [third-index estimate](docs/THIRD_INDEX.md) and the last-index estimate below. These are analytic arguments for review.
* [Vandermonde proof for last indices](docs/VANDERMONDE_TAILS.md). The alternate proof also gives a proposed $O_{P,b}(\log^3(2X))$ bound for the number of $n\le X$ solving $P(x)=b n!$ for an integer $x$, with fixed integral polynomial $P$ of degree at least two and fixed nonzero integer $b$. [Two Lean lemmas](lean/AuditVandermonde.lean) check the common divisor and floor sum identities.
* [Uniform last-index count](docs/UNIFORM_LAST_INDEX.md). For fixed $r\ge3$, the proposed count of $r$-term perfect powers of any exponent through maximum $X$ is $O_r(X^{r-2}\log^2 X)$. For $r=2$ it is $O(\log^3 X)$. The same bounds hold for powerful sums in any one prescribed square class, uniformly in the class.
* [Repeated differences in high factorial digits](docs/REPEATED_DIFFERENCES.md). For fixed $d \ge 2$, this draft bounds the number of words giving powers of any exponent at least $d$ by $2^{5N/(7d)+O_d(N/\log N)}$. It uses the positive, unshifted setting of the problem.
* [Square classification through 100 million with at most four terms](experiments/square_windows/classification.md). The ten solutions include 1. The search uses exact modular witnesses, an independent minimum sieve and a [400-band ledger](experiments/square_windows/one_large.csv). This has not been formalized in Lean.
* [Quadratic sieve weight](docs/QUADRATIC_WEIGHT.md). A different upper-bound argument gives the stronger proposed $O(N^{-3/100})$ fraction of powerful sums at every nonzero cardinality. It only concerns actual sums. The joint sieve below also estimates the number of local survivors at a different cutoff.
* [Joint sieve](docs/JOINT_SIEVE.md). The proposed bound for actual powerful sums is $O(N^{-1/100})$ as a fraction of all subsets of each nonzero size. For central cardinalities the draft also derives an asymptotic for words avoiding simple prime factors up to $\exp(N^{1/100})$. Survival need not imply powerfulness.
* [Nested collision sieve](docs/NESTED_COLLISION_SIEVE.md). This draft strengthens the above-index sieve method to an upper bound of $(1+o(1))(\log N)/N^{1/100}$ for the proportion of powerful sums, uniformly in cardinality. It applies to unextended sums and does not settle finiteness.
* [Sieve above the largest allowed index](docs/ABOVE_INDEX_SIEVE.md). The proposed uniform upper bound for the fraction of powerful sums among all $r$-subsets is $(1+o(1))(\log N)\exp(-\sqrt{\log N}/10)$. This asymptotic draft concerns actual sums, with no arbitrary later terms. It makes no finiteness claim.
* [Simple prime factors of unrestricted binary factorial sums](docs/SIMPLE_PRIME_SIEVE.md) and [bounds uniform in the number of terms](docs/UNIFORM_CARDINALITY.md). These analytic drafts concern the fraction of words that can extend to a powerful number. The [local admissibility argument](docs/LOCAL_ADMISSIBILITY.md) examines how many words survive every finite congruence test when the extension can vary.
* [Three Lean checks](lean/AuditSimplePrime.lean) cover the extension obstruction, the initial 21 consecutive indices and the three-phase polynomial identity. A [fourth Lean check](lean/AuditLocalPower.lean) proves the local power extension for coprime prefixes. They do not establish the asymptotic claims. From `lean/`, run `lake build Erdos1108Core` then `lake env lean AuditSimplePrime.lean` and `lake env lean AuditLocalPower.lean`.

The [reproduction guide](experiments/square_windows/README.md) includes the finite scripts. CI reruns the full square-minimum sieve, four of the 400 large-search bands and the arithmetic controls. The remaining bands require an explicit full replay.

**Literature context (Brindza–Erdős 1991):** The $v_p(F(S)) = 1$ valuation-locking argument shares the same core arithmetic idea as Theorem 1 of [Brindza and Erdős (1991)](https://doi.org/10.1017/S1446788700033255). This repository does not claim a new theoretical mechanism; its incremental contributions are the explicit infinite-family formulations valid for arbitrary finite suffixes (with no upper bound on the number of terms $r$, including the exact boundary characterization `locked_range_iff_family`), machine-checked Lean 4 certificates, and deterministic computational verification to higher finite bounds.

**Trivial solution `{1}` and `IsPowerful` boundary convention:** All reported solution counts include the trivial singleton $\{1\} \mapsto 1! = 1$. Specifically, the 19 perfect powers ($N \le 45$) and 26 powerful numbers ($N \le 26$) correspond to **18 nontrivial perfect powers** and **25 nontrivial powerful numbers** once $\{1\}$ is excluded (and similarly 19, 22, 23 nontrivial powerful subsets at $N = 8, 10, 12$ and 14 nontrivial square subsets at $N = 15$). In Lean (`Erdos1108Certs.Core`), `IsPowerful n` is defined as `∀ p ∈ n.primeFactors, p ^ 2 ∣ n`, which holds **vacuously** for both `0` and `1` (while `0` is excluded from the finite classifications and searches by the nonempty-subset condition).

| Result | Scope | Outcome |
| --- | --- | --- |
| Lean, infinite-family exclusions | Minimum index $2p-1$ for prime $p$ | No powerful sums or perfect powers of exponent at least two |
| Lean, infinite-family exclusion for squares | Minimum index $2tp-1$ for prime $p$, $t\ge 1$, $2t<p$ | No square sums |
| Lean, complete classifications | All nonempty subsets of $\{1,\ldots,N\}$ | 20, 23 and 24 powerful subsets at $N=8,10,12$ respectively, and 15 square subsets at $N=15$ |
| v3.2.1, perfect powers of any exponent at least two | Maximum index $N\le45$ | 19 hits, all with $N\le15$ |
| v3.2.1, powerful numbers | Maximum index $N\le26$ | 26 hits, all with $N\le15$ |

The $N=15$ square classification includes $1183893^2=1401602635449$, from the index set
$\{1,2,3,7,8,9,10,11,12,13,14,15\}$. The larger computational bounds are recorded in the C/Python release artifacts.

## Lean 4

Install [Elan](https://github.com/leanprover/elan). The toolchain is Lean v4.36.0. Lake obtains Mathlib from its official GitHub repository at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The checked-in manifest also locks the transitive dependencies.

From the repository root:

```sh
cd lean
lake exe cache get
lake build Erdos1108Core
```

`Erdos1108Core` is also the default `lake build` target. It includes the definitions, infinite-family exclusions and complete $N=8$ classification. On the Windows acceptance host, the first core build took 242 s after
Mathlib cache extraction, and a subsequent default build took 5.6 s. Cache retrieval
adds to initial setup time.

Build the heavy modules in separate Lake invocations before building the full entry point:

```sh
lake build Erdos1108Certs.SquareClosure15Full
lake build Erdos1108Certs.PowerfulClosure12
lake build Erdos1108Certs
lake env lean AuditCheck.lean
```

The full entry point includes all 17 certificate modules. `AuditCheck.lean` `#check`-s two additional exclusion theorems (`Erdos1108.not_powerful_of_min_eq_two_mul_prime_sub_one` and `Erdos1108.not_pow_of_min_eq_two_mul_prime_sub_one`) and runs `#print axioms` on the following seven declarations:

- `Erdos1108.locked_range_iff_family`
- `Erdos1108.not_sq_of_min_eq_even_mul_prime_sub_one`
- `Erdos1108.powerful_iff_mem_powerfulSets8Full`
- `Erdos1108.powerful_iff_mem_powerfulSets10Full`
- `Erdos1108.powerful_iff_mem_powerfulSets12Full`
- `Erdos1108.square_iff_mem_squares15Full`
- `Erdos1108.isPowerful_iff_sq_or_cube_of_lt_pow_five`

Against the prebuilt `.olean` artifacts on the 32 GiB Windows acceptance host, `lake env lean AuditCheck.lean` exits with status `0` (~14.7 s) and reports only `[propext, Classical.choice, Quot.sound]` for all seven `#print axioms` declarations, including `Erdos1108.square_iff_mem_squares15Full`. Note that the header comment in `lean/Erdos1108Certs/SquareClosure15Full.lean` mentioning that walking the full proof term under `#print axioms` exhausted memory is a historical note retained from an earlier lower-memory environment (left unmodified in the sealed source file to avoid invalidating or rebuilding the heavyweight `.olean`); hosts with tighter memory limits may still hit memory pressure when running `#print axioms` on `SquareClosure15Full`.

[PowerfulReduction.lean](lean/Erdos1108Certs/PowerfulReduction.lean) proves the remainder criterion used by Track 2. If $R>0$ and $R<p^5$ for every prime divisor $p$ of $R$, then $R$ is powerful exactly when it is a square or a cube. A remainder $R\le S$ after stripping all prime factors at most $\lfloor S^{1/5}\rfloor$ satisfies this fifth-power condition.

The following measurements are from separate Windows compilations of the two heavyweight source modules with dependency artifacts already present.

| Module | Wall time | Peak working set | Peak committed memory |
| --- | ---: | ---: | ---: |
| `SquareClosure15Full` | 335 s | 19.7 GiB | 65.0 GiB |
| `PowerfulClosure12` | 737 s | 21.1 GiB | 29.6 GiB |

Reserve physical memory and page-file or swap space, especially for the square certificate. Commit and resident memory are different measurements. The measured Windows host had about 32 GiB of RAM and an enabled page file. Build the two heavyweight targets sequentially on machines with similar resources.
The corresponding Lake targets in the fresh release tree took 352 s and 1,014 s,
respectively, including Lake artifact generation and any local dependencies.

## Reproduce the computation

Use 64-bit Python 3.10 or newer with SymPy and a C11 compiler that supports `unsigned __int128`. The published run used Windows, Python 3.14.5 and Clang. The examples write the new binary and results under the ignored `repro/` directory.

### Windows compilation with MinGW-w64

From `compute/` in an MSYS2 UCRT64 shell with GCC installed, CI builds the Windows library with:

```sh
mkdir -p repro
gcc -std=c11 -O3 -march=native -shared -static-libgcc hunt_1108_core.c -o repro/hunt_1108_core.dll
```

### Windows PowerShell

The following uses the compiler and import libraries supplied with the Lean v4.36.0 Windows toolchain. Run it from the repository root after setting up Lean.

```powershell
cd compute
python -m pip install sympy==1.14.0
New-Item -ItemType Directory -Force repro | Out-Null
$toolchain = (elan run leanprover/lean4:v4.36.0 lean --print-prefix).Trim()
$clang = Join-Path $toolchain 'bin/clang.exe'
$dll = Join-Path (Resolve-Path repro).Path 'hunt_1108_core.dll'
& $clang -std=c11 -O3 -march=native -shared --sysroot "$toolchain" -isystem "$toolchain/include/clang" -B "$toolchain/lib" -L "$toolchain/lib" -o $dll hunt_1108_core.c
if ($LASTEXITCODE -ne 0) { throw 'C compilation failed' }
$env:PYTHONIOENCODING = 'utf-8'
python -X utf8 test_hunt_1108.py --dll-path $dll
if ($LASTEXITCODE -ne 0) { throw 'Regression failed' }
python -X utf8 hunt_1108_fast.py --mode full_v32 --t1-end 45 --t2-end 26 --workers 24 --time-limit 600 --dll-path $dll --compiler-cmd $clang --out-dir repro
```

### Linux shell

Run from the repository root with Clang and Python available. Use a virtual environment if required by your distribution.

```sh
cd compute
python3 -m venv repro/.venv
. repro/.venv/bin/activate
python -m pip install sympy==1.14.0
clang -std=c11 -O3 -march=native -fPIC -shared hunt_1108_core.c -o repro/hunt_1108_core.so
export PYTHONIOENCODING=utf-8
python -X utf8 test_hunt_1108.py --dll-path repro/hunt_1108_core.so
python -X utf8 hunt_1108_fast.py --mode full_v32 --t1-end 45 --t2-end 26 --workers 24 --time-limit 600 --dll-path repro/hunt_1108_core.so --compiler-cmd clang --out-dir repro
```

On Linux, GCC also supports the documented Clang build command with `gcc` as the compiler. CI compiles the source with both compilers on Ubuntu.

The test suite reports 15 tests, including a small end-to-end run, malformed-input checks under `python -O`, and a Track 2 injection test at $N=29$ and $N=30$. The full command runs the $N\le19$ regression, completes both search ranges and assembles `repro/result_1108_release_v321.json`. Adjust the worker count and time limit for the host. Compare the reproduced search bounds, results and exact counts against the published JSON. Timings, system metadata and locally rebuilt binary hashes can differ.

### Sealed SHA-256 values

The following hashes cover the distributed inputs and outputs of the sealed run. The JSON separately records the digest of the local shared library used at runtime. Toolchain and platform affect that digest.

| File | SHA-256 |
| --- | --- |
| `hunt_1108_core.c` | `7e2c547319169225bf6254c1054af2d91925b18659c84a1cae0d617e393ab056` |
| `hunt_1108_fast.py` | `f702c16efeaa061c9bf4a75fbf0395a335d0e9e91c8a9521cee9389edde9dbba` |
| `build_v32_final.py` | `40ec54b139599c38df084a55eadfebebce0c7d371453edba235d9efa14a8d95f` |
| `result_1108_v321_regression.json` | `bd745c0b7d11a48d720883af382fd9d5e0c8c19f1e07c9fe62070bfaa0e6b8f3` |
| `result_1108_v321_track1.json` | `7b3e06cd15964d3cd81f8f7a0999e4fccd67baafddbb7aac12549600551e9e1d` |
| `result_1108_v321_track2.json` | `b15727ac270a2bae2b7983a03a1b9ef9de14fbd80648154fc92940b7ecfd7602` |
| `result_1108_release_v321.json` | `7f1d01f7af73ecca96357e71668cc724f354f9a79dcdf1498dd572b52471f185` |

## v1.0.2 audit changes

Track 1 deduplicates by index subset and stores one representative power identity. The `exp` field gives the exponent of that representative. The assembler independently recomputes every factorial sum, power identity and certified prime factorization in both the row and aggregate lists.

Single-track commands require valid inclusive endpoints. Each output records `requested_range`, `completed_range`, `complete` and `stop_reason`. The time budget is checked between rows. A timeout produces a partial report and a nonzero exit code by default. Pass `--allow-partial` to accept that partial run. Sealing requires both tracks to be complete.

Track 2 has full fifth-root prime coverage through $N=29$. A rejected C survivor in that range increments the unexpected-failure count and aborts the run. For $N\ge30$, exact Python verification removes any remaining false positives and reports them as `expected_python_filtered`. The `verification_failures` field reports unexpected failures only.

We thank the independent reviewer who reproduced the search on Linux and identified the export macro, witness-validation and partial-run exit-status issues. CI now builds and exercises the search on both Windows and Linux.

## v1.0.3 documentation update

`v1.0.3` is a **docs-only** clarification release updating `README.md` to explicitly state the Brindza–Erdős (1991) literature context, the inclusion of the trivial `{1}` solution and vacuous `IsPowerful` cases (`0` and `1`), and the exact seven-declaration `#print axioms` scope of `AuditCheck.lean` (clarifying the historical memory note in `SquareClosure15Full.lean`). No code files, Lean proofs, or computational artifacts were modified; all seven `v1.0.2` sealed SHA-256 digests and dual-platform CI verification results remain unchanged and valid.

## References and license

- B. Brindza and P. Erdős, [On some diophantine problems involving powers and factorials](https://doi.org/10.1017/S1446788700033255), *Journal of the Australian Mathematical Society, Series A* **51** (1991), 1–7.
- [Erdős Problem #1108 discussion](https://www.erdosproblems.com/forum/thread/1108).

The repository is distributed under the [MIT License](LICENSE).
