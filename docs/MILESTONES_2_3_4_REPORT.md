# Milestones 2, 3, and 4 — Technical Report & Formalization Summary

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Scope:** Independent post-`v3.0.0` extensions covering Diophantine hard tails (Milestone 2), ABC top-gap finiteness and clustering barriers (Milestone 3), and Lean 4 analytic bridges with `PrimeNumberTheoremAnd` compatibility auditing (Milestone 4).  
**Frozen-Zone Integrity:** Neither Paper 1 (`paper/`, `v2.0.0`), Paper 2 (`paper_v3/`, `v3.0.0`), the sealed `compute/` verification engine (`v3.2.1`, 7 SHA-256 hashes), nor the heavyweight finite closure modules (`SquareClosure15Full.lean`, `PowerfulClosure10.lean`, `PowerfulClosure12.lean`) are modified.

---

## 1. Milestone 2: Diophantine Hard Tails $8 + n! = y^k$ and $144 + n! = y^k$

In Paper 1 (`v2.0.0`, Theorem 5), every powerful 3-term factorial sum $n_1! + n_2! + n_3!$ with $2 \le n_1 < n_2 < n_3$ is unconditionally forced to lie on one of two shifted-factorial tails:
$$
(2! + 3!) + n_3! = 8 + n_3! \quad (n_3 \ge 4),
\qquad
(4! + 5!) + n_3! = 144 + n_3! \quad (n_3 \ge 6).
$$

### 1.1 Unconditional $p$-adic Classifications (Machine-Checked in Lean 4)

Formalized in [`lean/Erdos1108Certs/ShiftedTails.lean`](../lean/Erdos1108Certs/ShiftedTails.lean) (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Exact $2$-adic locking on $8 + n!$ (`eight_add_factorial_val_two`):**  
   For every $n \ge 6$, $2^4 = 16 \mid 6! \mid n!$, whereas $v_2(8) = 3$. By the ultrametric valuation property,
   $$
   v_2(8 + n!) = 3 \qquad (\forall n \ge 6).
   $$
   Consequently (`eight_add_factorial_not_pow_of_ne_three`), if $8 + n! = y^k$ with $n \ge 6$ and $k \ge 2$, then $k \mid 3$, forcing **$k = 3$ uniquely**. Checking $n \in \{4, 5\}$ ($8 + 4! = 32 = 2^5$ and $8 + 5! = 128 = 2^7$) yields a **complete unconditional classification** (`eight_add_factorial_pow_complete_ne_three`): for all $n \ge 4$ and all $k \ge 2$ with $k \neq 3$,
   $$
   2! + 3! + n! = y^k \iff (n, k) \in \{(4, 5), (5, 7)\}.
   $$

2. **Exact $3$-adic locking on $144 + n!$ (`oneFourFour_add_factorial_val_three`):**  
   For every $n \ge 9$, $3^3 = 27 \mid 9! \mid n!$, whereas $v_3(144) = v_3(2^4 \cdot 3^2) = 2$. Hence
   $$
   v_3(144 + n!) = 2 \qquad (\forall n \ge 9).
   $$
   Direct prime-valuation checks handle $n \in \{6, 7, 8\}$:
   - $144 + 6! = 864 = 2^5 \cdot 3^3$ ($\gcd(5, 3) = 1$, no $k$-th power for any $k \ge 2$),
   - $144 + 7! = 5184 = 2^6 \cdot 3^4 = 72^2$ ($\gcd(6, 4) = 2$, only $k = 2$),
   - $144 + 8! = 40464 = 3^2 \cdot 4496$ ($3 \nmid 4496 \implies v_3 = 2$, only $k = 2$).
   Therefore (`oneFourFour_add_factorial_not_pow_of_ge_three`), for all $n \ge 6$ and every $k \ge 3$, **$144 + n! = y^k$ has zero solutions**.

3. **Unconditional Corollary for All $k \ge 4$ (`three_term_ge_four_power_on_admissible_prefixes`):**  
   Combining Theorem 5 of Paper 1 with `three_term_ge_four_power_on_admissible_prefixes` yields an **unconditional complete classification of all $3$-term $k$-th powers ($2 \le n_1 < n_2 < n_3$) for every exponent $k \ge 4$**: the sole solutions are $(2, 3, 4; 2^5)$ and $(2, 3, 5; 2^7)$. The only remaining open perfect-power tails for $r = 3$ ($n_1 \ge 2$) are the two single-exponent Brocard–Ramanujan-type equations:
   $$
   8 + n! = y^3 \quad (n \ge 6), \qquad 144 + n! = y^2 \quad (n \ge 8).
   $$

### 1.2 Deterministic Multi-Prime Residue Sieve Through $n \le 1{,}000{,}000$

Implemented in [`experiments/shifted_tails_sieve.c`](../experiments/shifted_tails_sieve.c) and orchestrated/cross-checked by [`experiments/run_shifted_tails_sieve.py`](../experiments/run_shifted_tails_sieve.py) (summary artifact [`experiments/shifted_tails_1e6_summary.json`](../experiments/shifted_tails_1e6_summary.json)):

- **Method:** Select the first **22** primes $p > 10^6$ with $p \equiv 1 \pmod 6$ (`1000003` through `1000453`, all verified prime by deterministic trial division). For each prime $p$, $n! \not\equiv 0 \pmod p$ for all $n \le 10^6 < p$, and Euler's criterion checks exact quadratic non-residuosity $(144 + n!)^{(p-1)/2} \equiv -1 \pmod p$ and exact cubic non-residuosity $(8 + n!)^{(p-1)/3} \not\equiv 1 \pmod p$ via `uint128_t` modular arithmetic. Every candidate $n$ eliminated by at least one prime is unconditionally disproved.
- **Exact Result (`0.878s` C11 sieve, cross-checked against Python exact `math.isqrt` / integer cube root for $n \le 200$ with 0 mismatches):**
  - **$8 + n! = y^3$ for $4 \le n \le 1{,}000{,}000$:** **0 solutions**.
  - **$144 + n! = y^2$ for $6 \le n \le 1{,}000{,}000$:** **unique solution $n = 7$** ($144 + 7! = 5184 = 72^2$).

---

## 2. Milestone 3: ABC Conjecture Top-Gap Theory & Clustering Barriers

### 2.1 Conditional Top-Gap Finiteness Theorem (Variable-Length Subsets $S$)

Let $S = \{n_1 < n_2 < \dots < n_r\} \subset \mathbb{N}_{\ge 1}$ ($r \ge 2$) be a nonempty subset of **arbitrary variable cardinality $r$**, and write the canonical top split
$$
A := \sum_{j=1}^{r-1} n_j!, \qquad B := n_r!, \qquad C := F(S) = A + B.
$$
Set $g := \gcd(A, B)$ and consider the primitive triple $(a, b, c) = (A/g, B/g, C/g)$ with $a + b = c$ and $\gcd(a, b, c) = 1$.

**Proposition (ABC Top-Gap Finiteness).** *Assume the $abc$ conjecture. Fix $\delta > 0$.*
1. *For any fixed integer $k \ge 2$, there are only finitely many finite subsets $S = \{n_1 < \dots < n_r\} \subset \mathbb{N}_{\ge 1}$ ($r \ge 2$, variable length) satisfying the top-gap condition*
   $$
   n_r - n_{r-1} \ge \left(\frac{1}{k} + \delta\right) n_r
   $$
   *for which $F(S) = y^k$ is a $k$-th power.*
2. *There are only finitely many finite subsets $S$ ($r \ge 2$, variable length) satisfying*
   $$
   n_r - n_{r-1} \ge \left(\frac{1}{2} + \delta\right) n_r
   $$
   *for which $F(S)$ is powerful (2-full).*

**Proof.** Observe that:
- $g \cdot \operatorname{rad}(a) = g \cdot \operatorname{rad}(A/g) \le g \cdot (A/g) = A$ (machine-checked in Lean 4 as `Erdos1108.gcd_mul_rad_div_le` in [`lean/Erdos1108Certs/ABCBoundary.lean`](../lean/Erdos1108Certs/ABCBoundary.lean)).
- Since $A = \sum_{j=1}^{r-1} n_j! < 2 \cdot n_{r-1}!$ (as $\sum_{j=1}^{m-1} j! < m!$ for all $m \ge 3$, and trivially $A \le 2 \cdot n_{r-1}!$ for all $m \ge 1$), we have
  $$
  g \cdot \operatorname{rad}(a) \le 2 \cdot n_{r-1}!.
  $$
- Every prime dividing $b = n_r!/g$ satisfies $p \le n_r$, hence $\operatorname{rad}(b) \le \prod_{p \le n_r} p = e^{\vartheta(n_r)} = e^{(1 + o(1)) n_r}$.
- If $C = y^k$, then $\operatorname{rad}(c) \le \operatorname{rad}(C) \le C^{1/k}$. If $C$ is powerful, then every prime $p \mid C$ appears with exponent $\ge 2$, so $\operatorname{rad}(c) \le \operatorname{rad}(C) \le C^{1/2}$ (unified below as $C^{1/\kappa}$ with $\kappa = k$ or $\kappa = 2$).
- Applying the $abc$ conjecture with exponent $\varepsilon > 0$ to $(a, b, c)$ yields
  $$
  \frac{C}{g} = c \ll_\varepsilon \bigl(\operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)\bigr)^{1+\varepsilon}.
  $$
  Multiplying by $g$ and using $g \le g^{1+\varepsilon}$, $g\operatorname{rad}(a) \le 2 \cdot n_{r-1}!$, and $C \asymp n_r!$:
  $$
  n_r! \ll_\varepsilon \bigl(n_{r-1}! \cdot e^{(1+o(1))n_r} \cdot (n_r!)^{1/\kappa}\bigr)^{1+\varepsilon}.
  $$
  Taking logarithms and using Stirling's approximation $\log(m!) = m \log m - m + O(\log m)$:
  $$
  \left(1 - \frac{1+\varepsilon}{\kappa}\right) n_r \log n_r \le (1 + \varepsilon) n_{r-1} \log n_{r-1} + O(n_r).
  $$
  Since $n_{r-1} \le (1 - 1/\kappa - \delta) n_r$, we have $n_{r-1} \log n_{r-1} \le (1 - 1/\kappa - \delta) n_r \log n_r$. Choosing $\varepsilon = \delta / 4$ gives a strictly positive deficit
  $$
  \left(\delta - \varepsilon\left(1 - \delta\right)\right) n_r \log n_r \le O(n_r),
  $$
   which bounds $n_r \ll_{\delta, \kappa} 1$ with a constant independent of $r$, under $abc$. $\square$

**Extension to an internal gap.** The same conditional finiteness conclusion holds if **any** gap $n_{j+1}-n_j$ is at least $(1/\kappa+\delta)N$, where $N=n_r$. Split the sum at that gap into $A=\sum_{i\le j}n_i!$ and $B=\sum_{i>j}n_i!$. With $u=n_j$ and $v=n_{j+1}$, we have $A<2u!$ and $B=v!Q$ with $Q\le2N!/v!$. Hence
$$
\operatorname{rad}(B/g)\le\operatorname{rad}(B)
\le e^{\vartheta(v)}Q\le 2e^{O(N)}N!/v!.
$$
The same $abc$ inequality and $g\operatorname{rad}(A/g)\le A$ give
$$
N!\ll_\varepsilon\left(e^{O(N)}N!\frac{u!}{v!}(N!)^{1/\kappa}\right)^{1+\varepsilon}.
$$
The logarithmic saving from the gap is $\ln(v!/u!)\ge(v-u)\ln N-N$, because $\sum_{t=1}^{N}\ln(N/t)\le N$. Thus the logarithm of the quantity inside parentheses is at most $(1-\delta)N\ln N+O(N)$ once $v-u\ge(1/\kappa+\delta)N$. Taking $\varepsilon$ sufficiently small gives a contradiction for large $N$.

In particular, for fixed $r\ge2$ and $k\ge r$, $abc$ implies that only finitely many $r$-term factorial sums are $k$-th powers. The Brindza–Erdős bound on $n_1$ for fixed $r$ applies because a $k$-th power is powerful. Therefore the largest gap is at least $(N-O_r(1))/(r-1)$, which exceeds $(1/k+\delta)N$ for some fixed $\delta>0$ and all sufficiently large $N$. The argument applies regardless of which gap is largest. [Brindza–Erdős, Theorem 1](https://doi.org/10.1017/S1446788700033255)

### 2.2 Radical estimates for clustered indices

The gap proof in §2.1 needs a fixed positive saving in the exponent of the radical bound. For clustered indices, the bounds used there can lose that saving. The two examples below illustrate the estimates.

- For the top split of $\{1,N-1,N\}$ with composite $N\ge6$, $N\mid(N-1)!$ and $\gcd(1+(N-1)!,N!)=1$. Both facts are formalized in [ABCBoundary.lean](../lean/Erdos1108Certs/ABCBoundary.lean). With $A=1+(N-1)!$, $B=N!$, and $C=A+B$, the bound $\operatorname{rad}(AB)\le A e^{\vartheta(N)}$ has logarithm $(1+o(1))\ln C$. If $A$ happens to be squarefree, the exact value is $\ln\operatorname{rad}(AB)=\ln A+\vartheta(N)$, so $\ln\operatorname{rad}(AB)-\ln C=\vartheta(N)-\ln(1+B/A)$. This identity is conditional on squarefreeness at the given $N$.
- For $S=\{1,M,2M\}$, the split $\{1\}+\{M,2M\}$ gives $B=M!(1+(2M)!/M!)$. The bound $\operatorname{rad}(B)\le e^{\vartheta(M)}(1+(2M)!/M!)$ has logarithm $\tfrac12\ln C+O(M)$ by Stirling's formula. Using only $\operatorname{rad}(C)\le \sqrt C$ for a powerful or square value yields a bound on $\ln\operatorname{rad}(BC)$ of $\ln C+O(M)$. This estimate gives no fixed exponent saving. The cofactor $1+(2M)!/M!$ is coprime to $M!$, since every prime $p\le M$ has a multiple in $(M,2M]$.

The [finite factorization audit](../experiments/abc_clustering_summary.json) gives the exact radicals of the two summands after dividing by their gcd. Its historical fields named `hypothetical_q_k2_upper` insert an upper bound of $\tfrac12\ln C$ for the log radical of the result before dividing by the total log radical bound. For a primitive split, the unrounded value is a lower bound on quality when that radical bound applies. For a split with gcd $g>1$, multiply that value by $\ln(C/g)/\ln C$ to obtain the corresponding bound for the primitive triple. The audit establishes only finite radical values and estimates. The finite audit and the conditional gap theorem establish different claims.

---

## 3. Milestone 4: Lean 4 Analytic Bridge & `PrimeNumberTheoremAnd` Compatibility Audit

### 3.1 `AlexKontorovich/PrimeNumberTheoremAnd` Exact Compatibility Audit

Direct inspection of `AlexKontorovich/PrimeNumberTheoremAnd` (GitHub `main`) confirms **exact toolchain and Mathlib version alignment** with this repository:

| Component | `erdos-1108-certs` (`lean/`) | `AlexKontorovich/PrimeNumberTheoremAnd` | Compatibility |
|---|---|---|---|
| `lean-toolchain` | `leanprover/lean4:v4.36.0` | `leanprover/lean4:v4.36.0` | **Exact match** |
| `mathlib` commit (`lake-manifest.json`) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | **Exact match** |
| Relevant PNT+ interfaces | `Erdos1108.chebyshevTheta` | `Chebyshev.theta`, `Eθ`, `Eθ.numericalBound`, `HasPrimeInInterval`, `chebyshev_asymptotic` (`θ ~[atTop] id`) | Direct drop-in interface |

**Architectural Decision:** Rather than pulling the full `PrimeNumberTheoremAnd` dependency graph into our lightweight CI target `Erdos1108Core` (which currently compiles cleanly in seconds using Mathlib's prebuilt cache), we formalize the **complete self-contained Chebyshev-to-cofactor and trigonometric-contraction bridges directly in Mathlib `fc4f59e5`** in [`lean/Erdos1108Certs/AnalyticBridge.lean`](../lean/Erdos1108Certs/AnalyticBridge.lean), aligning `chebyshevTheta n = ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p` with PNT+'s `Chebyshev.theta` on $\mathbb{N}$. Whenever explicit Dusart (2018) `Eθ.numericalBound` constants are finalized in PNT+, plugging them into `two_term_not_powerful_of_theta_gt` and `three_term_not_powerful_of_theta_gt` requires zero structural refactoring.

### 3.2 Newly Formalized Analytic Theorems (`AnalyticBridge.lean`)

All 7 theorems compile cleanly in Lean `v4.36.0` with zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **`chebyshevTheta_sub_le_log_of_dvd`**: If every prime $q \in (y, n_1]$ divides a positive integer $A$, then $\vartheta(n_1) - \vartheta(y) \le \log A$.
2. **`log_cofactor_A2_le`**: Exact cofactor bound $\log(1 + n_2!/n_1!) \le (n_2 - n_1)\log n_2 + \log 2$ for $2 \le n_1 < n_2$.
3. **`log_cofactor_A3_le`**: Exact cofactor bound $\log(1 + n_2!/n_1! + n_3!/n_1!) \le (n_3 - n_1)\log n_3 + \log 3$ for $2 \le n_1 < n_2 < n_3$.
4. **`two_term_not_powerful_of_theta_gt`**: End-to-end Paper 1 Theorem 4 bridge — any Chebyshev gap $\vartheta(n_1) - \vartheta(\lfloor n_2/2 \rfloor) > (n_2 - n_1)\log n_2 + \log 2$ unconditionally proves `¬ IsPowerful (n1! + n2!)`.
5. **`three_term_not_powerful_of_theta_gt`**: End-to-end Paper 1 Theorem 5 bridge — any Chebyshev gap $\vartheta(n_1) - \vartheta(\lfloor n_3/2 \rfloor) > (n_3 - n_1)\log n_3 + \log 3$ unconditionally proves `¬ IsPowerful (n1! + n2! + n3!)`.
6. **`two_mul_abs_cos_le_two_sub_four_div_sq`**: Paper 2 (`v3.0.0`) Lemma 2.1 explicit phase-contraction bound $2|\cos(\pi r / q)| \le 2 - 4/q^2$ for all integers $q \ge 2$ and $1 \le r \le q - 1$ (proved via Jordan's inequality `Real.mul_le_sin` and the double-angle identity).
7. **`jensen_contraction_iter`**: Paper 2 (`v3.0.0`) Lemma 2.2 exponential contraction induction $S(L) \le \exp(-dL/b)$ from $S(0) = 1$ and $S(L+1) \le (1 - d/b) S(L)$.

---

## 4. Verification Summary

- **Lean 4 Core Axiom Audit (`lean/AuditCoreCheck.lean`):** **42 / 42** flagship theorems (expanded from 26/26 by adding 16 theorems across `ShiftedTails.lean`, `ABCBoundary.lean`, and `AnalyticBridge.lean`), zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
- **Lean 4 Full Library Audit (`lean/AuditCheck.lean`):** **43 / 43** audited declarations (including the untouched heavyweight closures at `8!`, `10!`, `12!`, and `15!`).
- **Deterministic Computation (`experiments/`):**
  - `run_shifted_tails_sieve.py`: 0.878s C11 22-prime sieve to $n = 10^6$ (0 cube solutions for $8 + n!$, unique square solution $n = 7$ for $144 + n!$, 0 mismatches on Python bigint cross-check $n \le 200$).
  - `abc_clustering_audit.py`: exact factorization verification across 15 composite $N \in [6, 26]$ (top-clustered barrier) and 9 even $N \in [6, 22]$ (all-3-bipartitions balanced barrier).
