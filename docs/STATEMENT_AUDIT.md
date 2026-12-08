# Statement Audit & Evidence Tier Mapping — Erdős Problem #1108

This appendix maps the mathematical statements of **Erdős Problem #1108** and all partial results in this repository across three strictly separated evidence tiers. Every Lean theorem statement below lists **all** formal hypotheses verbatim from the Lean source files so no omitted precondition can yield a counterexample.

1. **Tier 1 — Machine-Checked Lean 4 Formalizations** (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero `sorry`, zero `admit`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`).
2. **Tier 2 — Analytic Paper Proofs** (classical asymptotic density and explicit Chebyshev bounds proved on paper and cross-checked with 80-digit outward-rounded interval arithmetic).
3. **Tier 3 — Deterministic Computational Verification** (exact integer arithmetic, zero probabilistic primality testing, recursive Pocklington/Pratt/Morrison primality certificates, tree-conservation invariants, and SHA-256 provenance).

---

## 0. Conventions & Trivial Boundary Cases

- **Positive-index nonempty subset convention:** Throughout the Lean formalization, analytic theorems, and finite searches, a factorial sum is $F(S) = \sum_{n \in S} n!$ where $S \subset \mathbb{N}_{\ge 1}$ is a **nonempty** finite set of distinct **positive** integers, following Brindza–Erdős (1991) and `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1108.lean`. Configurations allowing $0$ as an additional index alongside $1$ (such as $0! + 1! + 2! = 4 = 2^2$) lie outside the scope of this paper and repository.
- **Trivial singleton $\{1\} \mapsto 1! = 1$:** All finite solution counts reported here include the trivial singleton $\{1\}$:
  - Perfect powers ($k \ge 2$, $N \le 45$): **19** total (**18** nontrivial excluding $\{1\}$).
  - Powerful numbers ($N \le 26$): **26** total (**25** nontrivial excluding $\{1\}$).
  - Lean finite classifications: $N=8,10,12$ powerful sets have 20, 23, 24 total (19, 22, 23 nontrivial); $N=15$ square sets have 15 total (14 nontrivial).
- **Vacuous `IsPowerful` and `IsPerfectPower` boundary conventions:**
  - In `lean/Erdos1108Certs/Core.lean`, `IsPowerful n` is defined as `∀ p ∈ n.primeFactors, p ^ 2 ∣ n`, which holds vacuously for `n = 0` and `n = 1`. Nonempty subsets always satisfy `0 < factSum S` (`Erdos1108.factSum_pos`), so `0` never occurs.
  - In `lean/Erdos1108Certs/GeneralPowerLocking.lean`, `IsPerfectPower n` is defined as `∃ k ≥ 2, ∃ x : ℕ, x ^ k = n`; for all `n ≥ 1`, `isPerfectPower_iff_exists_pos_base` proves equivalence with `∃ x ≥ 1, ∃ k ≥ 2, x ^ k = n`.
- **Global status:** Both global finiteness questions of Erdős #1108 (finitely many $k$-th powers for each $k \ge 2$, and finitely many powerful numbers in $A = \{F(S)\}$) remain **open**.

---

## 1. Tier 1 — Machine-Checked Lean 4 Statements

### Core Definitions (`Core.lean`, `GeneralPowerLocking.lean`, `TwoAdicDensity.lean`)

| Mathematical Concept | Lean Module | Exact Lean Identifier | Formal Definition |
|---|---|---|---|
| $k$-full integer | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.IsFull` | `∀ p ∈ n.primeFactors, p ^ k ∣ n` |
| Powerful integer ($2$-full) | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.IsPowerful` | `IsFull 2 n` |
| Finite sums of distinct positive factorials $A$ | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.FactorialSums` | `{m : ℕ \| ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ m = ∑ n ∈ S, n.factorial}` |
| Subset factorial sum $F(S)$ | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.factSum` | `∑ n ∈ S, n.factorial` |
| Perfect power ($k \ge 2$) | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.IsPerfectPower` | `∃ k ≥ 2, ∃ x : ℕ, x ^ k = n` |
| 2-adic square exclusion set $\mathcal{E}_2$ | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.InTwoAdicExclusion` | `1 ≤ m ∧ 2 ∣ (m + 1) ∧ Odd ((m.factorial).factorization 2)` |

### Flagship Formalized Theorems & Verified Axioms (Complete Preconditions)

Every theorem below has been audited via `#print axioms` in `lean/AuditCoreCheck.lean` (lightweight CI target `Erdos1108Core`, **20** declarations) and/or `lean/AuditCheck.lean` (full library `Erdos1108Certs`, **21** declarations), depending strictly on `[propext, Classical.choice, Quot.sound]`.

| Paper Reference | Complete Formal Statement (All Hypotheses Explicit) | Lean Module | Exact Lean Theorem | Audit File(s) | Axioms |
|---|---|---|---|---|---|
| Family 1 (powerful) | For any `S : Finset ℕ` and prime `p : ℕ` (`p.Prime`), if `∀ n ∈ S, 0 < n`, `∀ n ∈ S, 2 * p - 1 ≤ n`, and `2 * p - 1 ∈ S`, then `¬ IsPowerful (factSum S)` | `lean/Erdos1108Certs/InfiniteFamilies.lean` | `Erdos1108.not_powerful_of_min_eq_two_mul_prime_sub_one` | `AuditCoreCheck` (`#check` in `AuditCheck`) | `[propext, Classical.choice, Quot.sound]` |
| Family 1 (powers) | For any `S : Finset ℕ` and prime `p : ℕ` (`p.Prime`), if `∀ n ∈ S, 0 < n`, `∀ n ∈ S, 2 * p - 1 ≤ n`, and `2 * p - 1 ∈ S`, then `∀ k ≥ 2, ∀ m : ℕ, m ^ k ≠ factSum S` | `lean/Erdos1108Certs/InfiniteFamilies.lean` | `Erdos1108.not_pow_of_min_eq_two_mul_prime_sub_one` | `AuditCoreCheck` (`#check` in `AuditCheck`) | `[propext, Classical.choice, Quot.sound]` |
| Boundary characterization | For any `m : ℕ`, `(∃ p, p.Prime ∧ p ∣ m + 1 ∧ p ≤ m ∧ m < 2 * p) ↔ (∃ p, p.Prime ∧ m = 2 * p - 1)` | `lean/Erdos1108Certs/LockedExclusions.lean` | `Erdos1108.locked_range_iff_family` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Family 3 (squares) | For any `S : Finset ℕ`, `t : ℕ` (`1 ≤ t`), and prime `p : ℕ` (`p.Prime`, `2 * t < p`), if `∀ n ∈ S, 2 * t * p - 1 ≤ n` and `2 * t * p - 1 ∈ S`, then `¬ ∃ x : ℕ, x ^ 2 = factSum S` | `lean/Erdos1108Certs/InfiniteFamilies.lean` | `Erdos1108.not_sq_of_min_eq_even_mul_prime_sub_one` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Definition equivalence | For any `n : ℕ` with `1 ≤ n`, `IsPerfectPower n ↔ ∃ x ≥ 1, ∃ k ≥ 2, x ^ k = n` | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.isPerfectPower_iff_exists_pos_base` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 1(a)** | For nonempty `S : Finset ℕ` (`hS : S.Nonempty`, `∀ n ∈ S, 1 ≤ n`), prime `p : ℕ` (`p.Prime`), and `k ≥ 2`, if `p ∣ S.min' hS + 1` and `¬ k ∣ (S.min' hS)!.factorization p`, then `¬ ∃ x : ℕ, x ^ k = factSum S` | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.not_pow_of_not_dvd_val_min` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 1(b)** | For nonempty `S : Finset ℕ` (`hS : S.Nonempty`, `∀ n ∈ S, 1 ≤ n`), if `Finset.gcd (S.min' hS + 1).primeFactors (fun p => (S.min' hS)!.factorization p) = 1`, then `∀ k ≥ 2, ¬ ∃ x : ℕ, x ^ k = factSum S` (and `¬ IsPerfectPower (factSum S)`) | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.not_perfectPower_of_gcd_val_eq_one` (`not_isPerfectPower_of_gcd_val_eq_one`) | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 1(c)** | For nonempty `S : Finset ℕ` (`hS : S.Nonempty`, `∀ n ∈ S, 1 ≤ n`), prime `p : ℕ` (`p.Prime`), `1 ≤ a < p`, `k ≥ 2`, `¬ k ∣ (a - 1)`, and `S.min' hS + 1 = a * p`, we have `(S.min' hS)!.factorization p = a - 1 ∧ ¬ ∃ x : ℕ, x ^ k = factSum S` | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.not_pow_of_family_Fk` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 3(a)** | For nonempty `S : Finset ℕ` (`hS : S.Nonempty`, `∀ n ∈ S, 1 ≤ n`), if `InTwoAdicExclusion (S.min' hS)`, then `¬ ∃ x : ℕ, x ^ 2 = factSum S` | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.not_sq_of_inTwoAdicExclusion` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 3(b)** | For all `Q : ℕ`, `((Finset.Icc 1 (4 * Q)).filter InTwoAdicExclusion).card = Q` | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.card_twoAdicExclusion_four_mul` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 3(c)** | For all `X : ℕ`, `X / 4 ≤ ((Finset.Icc 1 X).filter InTwoAdicExclusion).card ≤ X / 4 + 1` | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.card_twoAdicExclusion_bounds` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 4 ($r=2$ bound)** | For `n1 n2 p : ℕ` with `2 ≤ n1`, `n1 < n2`, `p.Prime`, `p ≤ n1`, `n1 < 2 * p`, and `IsPowerful (n1! + n2!)`, we have `n2 < 2 * p` | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.two_term_upper_bound_of_prime` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 4 ($r=2$ cofactor)** | For `n1 n2 q : ℕ` with `2 ≤ n1`, `n1 < n2`, `q.Prime`, `q ≤ n1`, `n2 < 2 * q`, and `IsPowerful (n1! + n2!)`, we have `q ∣ (1 + n2! / n1!)` | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.two_term_prime_dvd_cofactor` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 ($r=3$, $n_2$)** | For `n1 n2 n3 p : ℕ` with `2 ≤ n1`, `n1 < n2`, `n2 < n3`, `p.Prime`, `p ≤ n1`, `n1 < 2 * p`, and `IsPowerful (n1! + n2! + n3!)`, we have `n2 < 2 * p` | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.three_term_n2_upper_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 ($r=3$, $n_3$)** | For `n1 n2 n3 p2 : ℕ` with `2 ≤ n1`, `n1 < n2`, `n2 < n3`, `p2.Prime`, `p2 ≤ n1`, `n2 < 2 * p2`, `¬ p2 ∣ (1 + n2! / n1!)`, and `IsPowerful (n1! + n2! + n3!)`, we have `n3 < 2 * p2` | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.three_term_n3_upper_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 ($r=3$ cofactor)** | For `n1 n2 n3 q : ℕ` with `2 ≤ n1`, `n1 < n2`, `n2 < n3`, `q.Prime`, `q ≤ n1`, `n3 < 2 * q`, and `IsPowerful (n1! + n2! + n3!)`, we have `q ∣ (1 + n2! / n1! + n3! / n1!)` | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.three_term_prime_dvd_cofactor` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 (prefix `(6,9)`)** | For `n3 : ℕ` with `9 < n3` and `IsPowerful (6! + 9! + n3!)`, we have `n3 ≤ 201` (locked by prime `101`) | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.prefix_6_9_n3_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 (prefix `(10,12)`)** | For `n3 : ℕ` with `12 < n3` and `IsPowerful (10! + 12! + n3!)`, we have `n3 ≤ 37` (locked by prime `19`) | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.prefix_10_12_n3_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Track 2 reduction lemma | For `R : ℕ` with `0 < R` and `∀ p ∈ R.primeFactors, R < p ^ 5`, `IsPowerful R ↔ (∃ a : ℕ, a ^ 2 = R) ∨ (∃ b : ℕ, b ^ 3 = R)` | `lean/Erdos1108Certs/PowerfulReduction.lean` | `Erdos1108.isPowerful_iff_sq_or_cube_of_lt_pow_five` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=8$ powerful | For `S : Finset ℕ` with `S ∈ (Finset.Icc 1 8).powerset` and `S.Nonempty`, `IsPowerful (factSum S) ↔ S ∈ powerfulSets8Full` (20 sets) | `lean/Erdos1108Certs/Closure8Full.lean` | `Erdos1108.powerful_iff_mem_powerfulSets8Full` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=10$ powerful | For `S : Finset ℕ` with `S ∈ (Finset.Icc 1 10).powerset` and `S.Nonempty`, `IsPowerful (factSum S) ↔ S ∈ powerfulSets10Full` (23 sets) | `lean/Erdos1108Certs/PowerfulClosure10.lean` | `Erdos1108.powerful_iff_mem_powerfulSets10Full` | `AuditCheck` (heavy target) | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=12$ powerful | For `S : Finset ℕ` with `S ∈ (Finset.Icc 1 12).powerset` and `S.Nonempty`, `IsPowerful (factSum S) ↔ S ∈ powerfulSets12Full` (24 sets) | `lean/Erdos1108Certs/PowerfulClosure12.lean` | `Erdos1108.powerful_iff_mem_powerfulSets12Full` | `AuditCheck` (heavy target) | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=15$ squares | For `S : Finset ℕ` with `S ∈ (Finset.Icc 1 15).powerset` and `S.Nonempty`, `(∃ x : ℕ, x ^ 2 = factSum S) ↔ S ∈ squares15Full` (15 sets, incl. $1183893^2$) | `lean/Erdos1108Certs/SquareClosure15Full.lean` | `Erdos1108.square_iff_mem_squares15Full` | `AuditCheck` (heavy target) | `[propext, Classical.choice, Quot.sound]` |

---

## 2. Tier 2 — Analytic Paper Theorems (Not Formalized in Lean)

| Paper Reference | Mathematical Statement | Proof Basis | Verification & Numerical Support |
|---|---|---|---|
| **Theorem 2** | For every fixed integer $k \ge 2$ and real $X \ge 4$, $\#(\mathcal{F}_k \cap [1, X]) = \frac{k - 1}{k}(\ln 2)X + O(X/\ln X)$ with an absolute implied constant, where $\mathcal{F}_k = \{m \ge 1 : m + 1 = ap,\; p \text{ prime},\; 1 \le a < p,\; k \nmid (a - 1)\}$. | Paper proof via unique factorization of $m+1=ap$ ($a < p$), Prime Number Theorem $\pi(t) = t/\ln t + O(t/\ln^2 t)$, and uniform Abel partial summation. | Verified empirically up to $X = 10^8$ in `experiments/density_table_1e8.json` for $k = 2, 3, 5$ with $O(1/\ln X)$ convergence. |
| **Theorem 4 (complete $r=2$ classification, $n_1 \ge 2$)** | For $2 \le n_1 < n_2$, the only powerful sums $n_1! + n_2!$ are $(2,3) \mapsto 8$ and $(4,5) \mapsto 144$ (analytic tail: no solutions for $n_1 \ge 200{,}000$). | Dusart (2018) Prop. 5.4 ($x \ge 89{,}693$) + Thm. 4.2 ($k = 4, \eta_4 = 151.3$) + Lean `EffectiveTwoThree.lean` + deterministic scan to $10^7$. | Cross-checked in 80-digit outward-rounded interval arithmetic (`experiments/verify_paper_constants.py`, `python -O` safe): $\text{LHS}/n_1 \ge 0.488 > 0.009 \ge \text{RHS}/n_1$ (exact ratio $> 61.04\times$). |
| **Theorem 5 (admissible-prefix restriction, $r=3$, $n_1 \ge 2$)** | Every powerful sum $n_1! + n_2! + n_3!$ with $2 \le n_1 < n_2 < n_3$ has $(n_1, n_2) \in \{(2,3),(4,5)\}$ (analytic tail: no solutions for $n_1 \ge 8{,}000{,}000$). | Dusart (2018) Prop. 5.4 + Thm. 4.2 ($k = 2, \eta_2 = 0.2$, $x \ge 3{,}594{,}641$) + Lean `EffectiveTwoThree.lean` + scan to $10^7$ + 217/217 Pratt/Morrison certs. | Cross-checked in 80-digit outward-rounded interval arithmetic (`experiments/verify_paper_constants.py`): exact $C_1 \le 1.246800$, $C_2 \le 2.559382$ (clean rational $C_1 \le 1.3$, $C_2 \le 2.7 \implies \text{LHS}/n_1 > 0.492 > 0.186 > \text{RHS}/n_1$, ratio $> 2.64\times$; exact ratio $> 2.7999\times$). |
| **Literature attribution** | Brindza–Erdős (1991), Theorem 1 proves an ineffective upper bound on the smallest index ($n_1 \ll_r 1$) for powerful $r$-term factorial sums; single-prime valuation locking $v_p(F(S)) = 1$ shares this core arithmetic mechanism. | Classical $p$-adic ultrametric valuation property. | Referenced in `README.md` and paper Section 1. |

---

## 3. Tier 3 — Deterministic Computational Bounds & Certificates

All computational results below use exact integer arithmetic and **zero probabilistic primality testing** (every leaf prime $\le 10^{10}$ is verified by exact trial division; every prime $> 10^{10}$ is verified by a self-contained recursive Pocklington/Pratt/Morrison primality certificate).

| Artifact | Scope | Method & Integrity Checks | Verified Outcome |
|---|---|---|---|
| `compute/result_1108_release_v321.json` (Track 1) | All nonempty $S \subseteq \{1, \dots, 45\}$ ($2^{45}-1$ subsets), all exponents $k \ge 2$ | Multi-mod C11 DFS ($k=2,3,5$) + exact factorial-base inversion ($k \ge 7$) + arbitrary-precision Python root check; 135/135 DFS tree-conservation checks; 7 sealed SHA-256 hashes (`v1.0.2`). | **19** perfect powers total (18 nontrivial), all with $\max S \le 15$; **0** new solutions for $16 \le \max S \le 45$. |
| `compute/result_1108_release_v321.json` (Track 2) | All nonempty $S \subseteq \{1, \dots, 26\}$ ($2^{26}-1$ subsets), general powerful numbers | Exact `u128` prime-block stripping up to $B_5 = \lfloor S_N^{1/5} \rfloor$ + exact square/cube check (backed by Lean's `isPowerful_iff_sq_or_cube_of_lt_pow_five`); 26/26 DFS tree-conservation checks; 0 verification failures. | **26** powerful numbers total (25 nontrivial), all with $\max S \le 15$; **0** new solutions for $16 \le \max S \le 26$. |
| `experiments/density_table_1e8.json` | All starting indices $m \in [1, 10^8]$ across 9 checkpoints | Pure-integer linear Euler SPF sieve + exact Legendre formula (`experiments/density_scan.c`), independently cross-checked 7/7 against brute-force Python Legendre scan up to $X = 10{,}000$. | Measures $\mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_5$, $\mathcal{E}_2$ (exact $1/4$), $\mathcal{F}_2 \cup \mathcal{E}_2$, all locked squares, and all locked perfect powers ($G(m) = 1$) up to $10^8$. |
| `experiments/effective_r2_r3_summary.json` + `experiments/r3_prefix_certificates.json` | Effective $r = 2$ and $r = 3$ scan for $2 \le n_1 \le 10^7$ + all **217/217** `(6,9,n3)` ($10 \le n_3 \le 201$) and `(10,12,n3)` ($13 \le n_3 \le 37$) cases | Exact modular C11 scanner (`effective_r2_r3_scan.c`, cross-checked vs nested loop to $2 \times 10^4$ & brute-force Python to $25$) + zero-dependency fail-closed stdlib verifier (`experiments/verify_certificates.py`, `python -O` safe) + 80-digit interval audit (`experiments/verify_paper_constants.py`). | For $2 \le n_1 \le 10^7$: $r=2$ unique powerful solutions `[(2,3), (4,5)]` ($\theta$ one-step max failure $n_1 = 234$); $r=3$ main branch ($5.40 \times 10^9$ triples) has **0** powerful solutions; `(10,12,n3)` **25/25** and `(6,9,n3)` **192/192** (**217/217 total**) deterministically disproved with recursive Pocklington/Pratt/Morrison certificates for all primes $> 10^{10}$ (including the 101-digit prime cofactor at `n3 = 72`, 37-digit witness at `n3 = 74`, and 42-digit witness at `n3 = 84`). |
