# Statement Audit & Evidence Tier Mapping — Erdős Problem #1108

This appendix maps the mathematical statements of **Erdős Problem #1108** and all partial results in this repository across three strictly separated evidence tiers:

1. **Tier 1 — Machine-Checked Lean 4 Formalizations** (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero `sorry`, zero `admit`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`).
2. **Tier 2 — Analytic Paper Proofs** (classical asymptotic density results proved on paper, not formalized in Lean).
3. **Tier 3 — Deterministic Computational Verification** (exact integer arithmetic, zero probabilistic primality testing, tree-conservation invariants, and SHA-256 provenance).

---

## 0. Conventions & Trivial Boundary Cases

- **Positive-index nonempty subset convention:** Throughout the Lean formalization, analytic theorems, and finite searches, a factorial sum is $F(S) = \sum_{n \in S} n!$ where $S \subset \mathbb{N}_{\ge 1}$ is a **nonempty** finite set of distinct **positive** integers ($0! = 1!$ is excluded to avoid duplicate weight $1$). This matches Brindza–Erdős (1991) and `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1108.lean`.
- **Trivial singleton $\{1\} \mapsto 1! = 1$:** All finite solution counts reported here include the trivial singleton $\{1\}$:
  - Perfect powers ($k \ge 2$, $N \le 45$): **19** total (**18** nontrivial excluding $\{1\}$).
  - Powerful numbers ($N \le 26$): **26** total (**25** nontrivial excluding $\{1\}$).
  - Lean finite classifications: $N=8,10,12$ powerful sets have 20, 23, 24 total (19, 22, 23 nontrivial); $N=15$ square sets have 15 total (14 nontrivial).
- **Vacuous `IsPowerful` boundary:** In `lean/Erdos1108Certs/Core.lean`, `IsPowerful n` is defined as `∀ p ∈ n.primeFactors, p ^ 2 ∣ n`, which holds vacuously for `n = 0` and `n = 1`. Nonempty positive subsets always satisfy `factSum S > 0` (`Erdos1108.factSum_pos`), so `0` never appears.
- **Global status:** Both global finiteness questions of Erdős #1108 (finitely many $k$-th powers for each $k \ge 2$, and finitely many powerful numbers in $A = \{F(S)\}$) remain **open**.

---

## 1. Tier 1 — Machine-Checked Lean 4 Statements

### Core Definitions (`lean/Erdos1108Certs/Core.lean`, `GeneralPowerLocking.lean`, `TwoAdicDensity.lean`)

| Mathematical Concept | Lean Module | Exact Lean Identifier | Definition |
|---|---|---|---|
| $k$-full integer | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.IsFull` | `∀ p ∈ n.primeFactors, p ^ k ∣ n` |
| Powerful integer ($2$-full) | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.IsPowerful` | `IsFull 2 n` |
| Finite sums of distinct positive factorials $A$ | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.FactorialSums` | `{m : ℕ \| ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ m = ∑ n ∈ S, n.factorial}` |
| Subset factorial sum $F(S)$ | `lean/Erdos1108Certs/Core.lean` | `Erdos1108.factSum` | `∑ n ∈ S, n.factorial` |
| Perfect power ($k \ge 2$) | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.IsPerfectPower` | `∃ k ≥ 2, ∃ x : ℕ, x ^ k = n` |
| 2-adic square exclusion set $\mathcal{E}_2$ | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.InTwoAdicExclusion` | `1 ≤ m ∧ 2 ∣ (m + 1) ∧ Odd ((m.factorial).factorization 2)` |

### Flagship Formalized Theorems & Verified Axioms

Every theorem below has been audited via `#print axioms` in `lean/AuditCoreCheck.lean` (lightweight CI target `Erdos1108Core`, 19 declarations) and/or `lean/AuditCheck.lean` (full library `Erdos1108Certs`, 20 declarations), depending strictly on `[propext, Classical.choice, Quot.sound]`.

| Paper Reference | Mathematical Statement | Lean Module | Exact Lean Theorem | Audit File(s) | Axioms |
|---|---|---|---|---|---|
| Family 1 (powerful) | $\min S = 2p - 1$ ($p$ prime) $\implies F(S)$ is not powerful | `lean/Erdos1108Certs/InfiniteFamilies.lean` | `Erdos1108.not_powerful_of_min_eq_two_mul_prime_sub_one` | `AuditCoreCheck` (`#check` in `AuditCheck`) | `[propext, Classical.choice, Quot.sound]` |
| Family 1 (powers) | $\min S = 2p - 1$ ($p$ prime) $\implies \forall k \ge 2,\, F(S) \neq m^k$ | `lean/Erdos1108Certs/InfiniteFamilies.lean` | `Erdos1108.not_pow_of_min_eq_two_mul_prime_sub_one` | `AuditCoreCheck` (`#check` in `AuditCheck`) | `[propext, Classical.choice, Quot.sound]` |
| Boundary characterization | $\exists p$ prime with $p \mid m+1$ and $v_p(m!) = 1 \iff \exists p$ prime, $m = 2p-1$ | `lean/Erdos1108Certs/LockedExclusions.lean` | `Erdos1108.locked_range_iff_family` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Family 3 (squares) | $\min S = 2tp - 1$ ($t \ge 1, p > 2t$ prime) $\implies F(S) \neq x^2$ | `lean/Erdos1108Certs/InfiniteFamilies.lean` | `Erdos1108.not_sq_of_min_eq_even_mul_prime_sub_one` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem A (1)** | $p \mid (\min S + 1),\; k \ge 2,\; k \nmid v_p((\min S)!) \implies F(S) \neq x^k$ | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.not_pow_of_not_dvd_val_min` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem A (2)** | $\gcd_{p \mid (\min S + 1)} v_p((\min S)!) = 1 \implies \forall k \ge 2,\, F(S) \neq x^k$ | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.not_perfectPower_of_gcd_val_eq_one` (and `not_isPerfectPower_of_gcd_val_eq_one`) | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem A (3)** | $\min S + 1 = ap$ ($1 \le a < p$ prime, $k \nmid (a-1)$) $\implies v_p((\min S)!) = a-1 \land F(S) \neq x^k$ | `lean/Erdos1108Certs/GeneralPowerLocking.lean` | `Erdos1108.not_pow_of_family_Fk` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem C (excl.)** | $\min S \in \mathcal{E}_2 \implies F(S) \neq x^2$ | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.not_sq_of_inTwoAdicExclusion` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem C (exact)** | $|\mathcal{E}_2 \cap [1, 4Q]| = Q$ for all $Q \in \mathbb{N}$ | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.card_twoAdicExclusion_four_mul` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem C (bounds)** | $\lfloor X/4 \rfloor \le |\mathcal{E}_2 \cap [1, X]| \le \lfloor X/4 \rfloor + 1$ ($\Rightarrow \operatorname{dens}(\mathcal{E}_2) = 1/4$) | `lean/Erdos1108Certs/TwoAdicDensity.lean` | `Erdos1108.card_twoAdicExclusion_bounds` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 4 ($r=2$ bound)** | $2 \le n_1 < n_2,\; p \le n_1 < 2p,\; \text{IsPowerful}(n_1! + n_2!) \implies n_2 < 2p$ | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.two_term_upper_bound_of_prime` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 4 ($r=2$ cofactor)** | $2 \le n_1 < n_2,\; q \le n_1,\; n_2 < 2q,\; \text{IsPowerful}(n_1! + n_2!) \implies q \mid (1 + n_2!/n_1!)$ | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.two_term_prime_dvd_cofactor` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 ($r=3$, $n_2$)** | $2 \le n_1 < n_2 < n_3,\; p \le n_1 < 2p,\; \text{IsPowerful}(n_1!+n_2!+n_3!) \implies n_2 < 2p$ | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.three_term_n2_upper_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 ($r=3$, $n_3$)** | $p_2 \le n_1,\; n_2 < 2p_2,\; p_2 \nmid (1 + n_2!/n_1!),\; \text{IsPowerful}(n_1!+n_2!+n_3!) \implies n_3 < 2p_2$ | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.three_term_n3_upper_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 ($r=3$ cofactor)** | $2 \le n_1 < n_2 < n_3,\; q \le n_1,\; n_3 < 2q,\; \text{IsPowerful}(n_1!+n_2!+n_3!) \implies q \mid (1 + n_2!/n_1! + n_3!/n_1!)$ | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.three_term_prime_dvd_cofactor` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 (prefix `(6,9)`)** | $9 < n_3,\; \text{IsPowerful}(6! + 9! + n_3!) \implies n_3 \le 201$ (locked by $p = 101$) | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.prefix_6_9_n3_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 (prefix `(10,12)`)** | $12 < n_3,\; \text{IsPowerful}(10! + 12! + n_3!) \implies n_3 \le 37$ (locked by $p = 19$) | `lean/Erdos1108Certs/EffectiveTwoThree.lean` | `Erdos1108.prefix_10_12_n3_bound` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Track 2 reduction lemma | $R > 0$ and $\forall p \mid R,\, R < p^5 \implies (R \text{ powerful} \iff R = a^2 \lor R = b^3)$ | `lean/Erdos1108Certs/PowerfulReduction.lean` | `Erdos1108.isPowerful_iff_sq_or_cube_of_lt_pow_five` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=8$ powerful | $F(S)$ powerful $\iff S \in \text{powerfulSets8Full}$ (20 sets) | `lean/Erdos1108Certs/Closure8Full.lean` | `Erdos1108.powerful_iff_mem_powerfulSets8Full` | `AuditCoreCheck`, `AuditCheck` | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=10$ powerful | $F(S)$ powerful $\iff S \in \text{powerfulSets10Full}$ (23 sets) | `lean/Erdos1108Certs/PowerfulClosure10.lean` | `Erdos1108.powerful_iff_mem_powerfulSets10Full` | `AuditCheck` (heavy target) | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=12$ powerful | $F(S)$ powerful $\iff S \in \text{powerfulSets12Full}$ (24 sets) | `lean/Erdos1108Certs/PowerfulClosure12.lean` | `Erdos1108.powerful_iff_mem_powerfulSets12Full` | `AuditCheck` (heavy target) | `[propext, Classical.choice, Quot.sound]` |
| Complete $N=15$ squares | $F(S) = x^2 \iff S \in \text{squares15Full}$ (15 sets, incl. $1183893^2$) | `lean/Erdos1108Certs/SquareClosure15Full.lean` | `Erdos1108.square_iff_mem_squares15Full` | `AuditCheck` (heavy target) | `[propext, Classical.choice, Quot.sound]` |

---

## 2. Tier 2 — Analytic Paper Theorems (Not Formalized in Lean)

| Paper Reference | Mathematical Statement | Proof Basis | Numerical Support |
|---|---|---|---|
| **Theorem B** | For every fixed $k \ge 2$, the family $\mathcal{F}_k = \{m \ge 1 : m + 1 = ap,\; p \text{ prime},\; 1 \le a < p,\; k \nmid (a - 1)\}$ has exact natural density $\operatorname{dens}(\mathcal{F}_k) = \frac{k - 1}{k} \ln 2$. | Paper proof via Mertens' second theorem / partial summation over $a < \sqrt{X}$ and uniform residue distribution of $a \bmod k$. | Verified empirically up to $X = 10^8$ in `experiments/density_table_1e8.json` for $k = 2, 3, 5$ with $O(1/\ln X)$ convergence. |
| **Literature attribution** | Single-prime valuation locking $v_p(F(S)) = 1$ shares its core arithmetic mechanism with Brindza–Erdős (1991), Theorem 1. | Classical $p$-adic ultrametric valuation property. | Referenced in `README.md` and paper introduction. |

---

## 3. Tier 3 — Deterministic Computational Bounds & Experiments

All computational results below use exact integer arithmetic and zero probabilistic primality testing. They provide verified finite-horizon bounds and empirical density measurements, not proofs of asymptotic finiteness.

| Artifact | Scope | Method & Integrity Checks | Verified Outcome |
|---|---|---|---|
| `compute/result_1108_release_v321.json` (Track 1) | All nonempty $S \subseteq \{1, \dots, 45\}$ ($2^{45}-1$ subsets), all exponents $k \ge 2$ | Multi-mod C11 DFS ($k=2,3,5$) + exact factorial-base inversion ($k \ge 7$) + arbitrary-precision Python root check; 135/135 DFS tree-conservation checks; 7 sealed SHA-256 hashes (`v1.0.2`). | **19** perfect powers total (18 nontrivial), all with $\max S \le 15$; **0** new solutions for $16 \le \max S \le 45$. |
| `compute/result_1108_release_v321.json` (Track 2) | All nonempty $S \subseteq \{1, \dots, 26\}$ ($2^{26}-1$ subsets), general powerful numbers | Exact `u128` prime-block stripping up to $B_5 = \lfloor S_N^{1/5} \rfloor$ + exact square/cube check (backed by Lean's `isPowerful_iff_sq_or_cube_of_lt_pow_five`); 26/26 DFS tree-conservation checks; 0 verification failures. | **26** powerful numbers total (25 nontrivial), all with $\max S \le 15$; **0** new solutions for $16 \le \max S \le 26$. |
| `experiments/density_table_1e8.json` | All starting indices $m \in [1, 10^8]$ across 9 checkpoints | Pure-integer linear Euler SPF sieve + exact Legendre formula (`experiments/density_scan.c`), independently cross-checked 7/7 against brute-force Python Legendre scan up to $X = 10{,}000$. | Measures $\mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_5$, $\mathcal{E}_2$ (exact $1/4$), $\mathcal{F}_2 \cup \mathcal{E}_2$, all locked squares, and all locked perfect powers ($G(m) = 1$) up to $10^8$. |
| `experiments/effective_r2_r3_summary.json` | Effective $r = 2$ and $r = 3$ scan for $2 \le n_1 \le 10^7$ + `(6,9,n3)` / `(10,12,n3)` prefix closures | Exact modular C11 scanner (`effective_r2_r3_scan.c`, cross-checked vs nested loop to $2 \times 10^4$ & brute-force Python to $25$) + C Montgomery ECM/$p\pm 1$/Rho witness verifier (`crack_6_9_witnesses.py`) + 50-digit interval audit (`verify_paper_constants.py`). | For $2 \le n_1 \le 10^7$: $r=2$ unique powerful solutions `[(2,3), (4,5)]` ($\theta$ one-step max failure $n_1 = 234$); $r=3$ main branch ($5.40 \times 10^9$ triples) has **0** powerful solutions; `(10,12,n3)` **25/25** disproved; `(6,9,n3)` **192/192 (100%)** disproved with Pratt-certified single-prime witnesses (incl. 37-digit witness for $n_3 = 74$ and 42-digit witness for $n_3 = 84$). |
