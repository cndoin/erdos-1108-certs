# Paper 3 outline

**Working title** — Valuation locking, exceptional minima, and explicit bounds for factorial sums

**Author** — Dezhao Lin · ORCID [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082)

**Target journals** — *Journal of Number Theory* or *Acta Arithmetica*

**Status** — Manuscript outline. Every unformalized analytic claim is a **Tier 2 paper draft (pending independent peer review)**. The two global finiteness questions of Erdős Problem #1108 remain open.

## 1. Introduction and statements

Define $F(S)=\sum_{n\in S}n!$, $m=\min S$, $N=\max S$, and $r=|S|$ for a nonempty finite set of positive indices. State both finiteness questions, for perfect powers and powerful numbers. Identify the prior fixed-$r$ minima bounds and the earlier finite and Lean-certified classifications. Introduce the three central results as separate statements: density one for the specific invariant $G(m)$, a quantitative bound for minima supporting any perfect power, and an explicit cutoff for four-term powerful sums. A short table should give each result's hypotheses, quantifiers, and evidence tier.

## 2. Valuation locking and verified arithmetic

- Establish the modular lifting criterion and the prime-factorial valuation formula.
- Define $G(m)=\gcd\{v_p(m!):p\text{ prime},\ p\mid m+1\}$. Invoke the Lean lemma that $G(m)=1$ excludes all perfect-power exponents simultaneously.
- Present Stage 2 Wilson and quotient congruence obstructions with their precise cutoffs. Report the $10^8$ deterministic congruence scan as Tier 3 and identify the 76/76 core declarations and standard Lean axioms in the audit manifest. Give the scan domain separately from the formal statements. [Congruence obstructions](CONGRUENCE_OBSTRUCTIONS.md) · [Core manifest](../lean/AuditCoreCheck.lean)

## 3. Density one for the invariant in Conjecture 4.1

State $\operatorname{dens}\{m:G(m)=1\}=1$ as a Tier 2 paper draft. Give the two prime bands, the affine local identities, the carry-free blocks, the exceptional-pair estimates, and the treatment of fixed and large divisors. Isolate the steps using Erdős–Turán discrepancy, fixed-$q$ joint equidistribution, and the base-digit-sum equality bound. Mark the five formalized local identities as Tier 1. Derive simultaneous perfect-power exclusion by applying the locking lemma in Section 2 to the density-one set. [Conjecture 4.1 draft](CONJECTURE_41_PROOF.md)

## 4. Quantitative exceptional minima and the support-size bound

- Define $E(X)$ as the number of $m\le X$ supporting a perfect power for some $S$ and some exponent $k\ge2$. State the proposed bound $E(X)\ll X/(\ln X)^{1/250}$. Use nearby prime multiples, Matomäki–Radziwiłł estimates, and the separate large-divisor count. The valuations used here include primes arising at offsets beyond $m+1$.
- Prove $|S|\gg\ln m$ for every perfect-power support with sufficiently large $m$, uniformly in $k$. Explain the prime weights in the locked intervals, then count the disjoint intervals that must meet $S$.
- Present the adjacent-gap bound for powerful sums as a separate proposition if space allows. Give the even-shift average $2$ of the Hardy–Littlewood singular series and the Cauchy–Schwarz comparison. [Analytic frontier, Draft PR #8](https://github.com/cndoin/erdos-1108-certs/pull/8) · [Four-term draft](FOUR_TERM_AND_EXPLICIT_R_FRONTIER.md)

## 5. Explicit bounds by term count and four-term classifications

Prove the explicit general-$r$ cutoff for powerful sums by weighting successive intervals of primes. For $r=4$, present the error and gap regimes and the final hybrid bound $m<36{,}500{,}000$. State the Python/Numba baseline through $10^6$, the C11 cross-check through $2\cdot10^6$, and the OpenMP extension through $36{,}499{,}999$. Combine the Tier 3 computation and Tier 2 bound to exclude the $m\ge1001$ four-term powerful regime. Distinguish powerful and perfect-power exclusions at low minima, and the statuses of the exponent-specific tails from $m\in\{1,2,3,4\}$. Put the sourced segment tables, 80-digit audit rationale, and unbounded-last-index certificates in the reproducibility appendix. [Four-term draft](FOUR_TERM_AND_EXPLICIT_R_FRONTIER.md)

## 6. Scaled Brocard–Pell equations and sparse solutions

Start with the Tier 1 equivalence for $144+n!=y^2$ and $n!=576a(a+1)$. Present the Tier 2 bound $O_C((\ln 2X)^3)$ for solutions of $n!=Ca(a+1)$ with $n\le X$ and fixed $C$, followed by the factor-partition and gap arguments. In the separate Pell statement, give the hypotheses on the squarefree part and the index window explicitly before deriving $j\in\{1,2\}$. Explain the quadratic-reciprocity Rédéi block and lower rank bound, with the diagonal convention stated. Include the Tier 3 Pell-partition and shifted-tail checks with their exact domains and link to the scripts. [Brocard–Pell draft in PR #8](https://github.com/cndoin/erdos-1108-certs/blob/fcb6df3985f9d05b171159a6f3a84685d7f724ac/docs/BROCARD_PELL_STRUCTURE.md) · [Merged computation in PR #12](https://github.com/cndoin/erdos-1108-certs/pull/12)

## 7. Conditional finiteness and open regimes

State the version of $abc$ and give the split into adjacent factorial gaps. Under $abc$, record fixed-cardinality finiteness for exponents $k\ge r$ and the four-term draft's extension to $k\ge r-1$ when $m\ge2$ and $r\ge3$. Give the conditional fixed-prefix tails separately.

| Open regime | Boundary to state |
|---|---|
| Brocard–Ramanujan square tails | $1+n!=y^2$ and $144+n!=y^2$ remain open unconditionally. |
| Powerful shifted tails | The non-perfect-power powerful cases remain open unconditionally, including $8+n!$. |
| Multi-term supports containing $1!$ | Clustered tails include squares and general powerful values left open by the three-term $abc$ argument. |
| High-cardinality clustered supports | A density-zero set of possible minima can still contain infinitely many supports. Small adjacent gaps break the current single-split argument. |

[Stage 4](STAGE4_ABC_AND_OPEN_FRONTIER.md) · [Four-term extension, §6](FOUR_TERM_AND_EXPLICIT_R_FRONTIER.md)

## 8. Appendices and submission checks

| Appendix | Contents |
|---|---|
| A. Dependencies | Valuation locking underlies Sections 3–5. Section 3 concerns primes dividing $m+1$. Section 4 adds valuations from nearby offsets. Section 6 uses an independent factorial factorization. Section 7 invokes $abc$ and the fixed-cardinality minimum bound. |
| B. Analytic proof details | Discrepancy and digit-sum lemmas, uniformity of the quantitative estimates, prime-distribution source tables, and strict treatment of interval endpoints. |
| C. Computational evidence | Commit-pinned Lean manifest, the congruence and four-term scan domains, the C11 invocation and JSON summary, finite prime and root checks under Python optimization, and runtime and dependency versions. |
| D. Referee checklist | Scope of the two-scale proof, normalization of prime-pair estimates, separation of finite and asymptotic claims, uniformity of the Pell hypotheses, and all conditional dependencies. |

In the abstract and conclusion, give independent statements for analytically excluded ranges, exhaustively checked ranges, and the remaining regimes. Maintain the Tier 2 review status for the paper arguments.
