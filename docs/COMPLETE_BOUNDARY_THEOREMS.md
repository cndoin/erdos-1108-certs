# The Complete Structural Boundary of Erdős Problem #1108

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Zenodo Concept DOI:** [`10.5281/zenodo.24953012`](https://doi.org/10.5281/zenodo.24953012) (`v2.0.0`: [`10.5281/zenodo.24982309`](https://doi.org/10.5281/zenodo.24982309), `v3.0.0`: [`10.5281/zenodo.24982447`](https://doi.org/10.5281/zenodo.24982447))  
**Verification Standard:** Every algebraic and structural theorem below is machine-checked in Lean `v4.36.0` / Mathlib `fc4f59e5` (**59 / 59** Core theorems in `AuditCoreCheck.lean`, **60 / 60** Full library in `AuditCheck.lean`, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`). Every explicit analytic constant is verified in **80-digit outward-rounded interval arithmetic** (`mpmath.iv`, `python -O` safe).

---

## Executive Summary: What Is Completely Proved vs. The Exact Irreducible Frontier

Let $A = \bigl\{ F(S) := \sum_{n \in S} n! : \emptyset \neq S \subset \mathbb{N}_{\ge 1} \text{ finite} \bigr\}$ be the set of finite sums of distinct positive factorials (matching Brindza–Erdős 1991 and `google-deepmind/formal-conjectures`). Erdős Problem #1108 asks whether $A$ contains only finitely many $k$-th powers ($k \ge 2$) and only finitely many powerful (2-full) numbers.

Because $1! + n! = 1 + n! \in A$, **any unconditional resolution of full Erdős #1108 strictly implies Brocard's problem ($n! + 1 = y^2$, open since 1876)**. Our work therefore establishes the **sharpest systematic characterization of the complete boundary of Erdős #1108**, proving four interlocking unconditional theorem suites and isolating the exact three-part irreducible frontier:

| Regime of $S = \{n_1 < \dots < n_r\}$ | Status | Complete Characterization / Sharp Bound | Verification Tier |
|---|---|---|---|
| $r = 1$ ($n!$) | **Completely Solved** | Only $\{1\} \mapsto 1$ is powerful / $k$-th power. | Classical (Bertrand) |
| $r = 2$, $n_1 \ge 2$ ($n_1! + n_2!$) | **Completely Solved** | Only $(2,3) \mapsto 8 = 2^3$ and $(4,5) \mapsto 144 = 12^2$ (all powerful & all $k \ge 2$). | Paper 1 Thm 4 + Lean 4 + 80-digit `iv` |
| **$r = 3$, $n_1 \ge 2$, ALL $k \ge 3$** | **Restricted classification; the Brocard-type square tail remains open** | **Only $(2,3,4) \mapsto 32 = 2^5$ and $(2,3,5) \mapsto 128 = 2^7$.** In particular **$8 + n! = y^3$ has 0 solutions for all $n \ge 4$** and **$144 + n! = y^k$ has 0 solutions for all $k \ge 3$**. | **Theorem 1 below** (`CubeTailClosure.lean` + `ShiftedTails.lean` + BMOR 2018 + 80-digit `iv` + $10^6$ sieve) |
| $r = 3$, $n_1 \ge 2$, $k = 2$ (squares) | **Reduced to 1 Equation** | Unconditionally reduced to the single Brocard-type tail **$144 + n_3! = y^2$** ($n_3 \ge 6$); unique solution $n_3 = 7$ ($72^2$) verified through $n_3 \le 1{,}000{,}000$. | Paper 1 Thm 5 + `ShiftedTails.lean` + C11 sieve |
| $r = 3$, $n_1 \ge 2$, non-power powerful | **Reduced to 2 Tails** | Unconditionally reduced to $8 + n_3!$ and $144 + n_3!$ (with **all** perfect powers $y^k$ on $8 + n_3!$ now eliminated!). | Paper 1 Thm 5 + Theorem 1 below |
| **Arbitrary fixed prefix $P$, arbitrary suffix $T$** | **Completely Characterized (NEW)** | **Hereditary Prefix-Locking Theorem:** $P$ can generate infinitely many powerful (resp. $k$-th power) sums $F(P \sqcup T)$ with $\min T \to \infty$ **only if $F(P)$ itself is powerful (resp. a $k$-th power)**; every tail exponent must divide $G_{\text{pref}}(P) = \gcd_{p \mid F(P)} v_p(F(P))$. | **Theorem 2 below** (`PrefixLocking.lean`, 100% Lean 4) |
| **Arbitrary cardinality $r \ge 2$, $n_1 \ge 2$** | **Effective Quantitative Bound (NEW)** | Quantitative strengthening of Brindza–Erdős (1991): unconditionally $n_1 \le \exp\bigl((40/19 + o(1)) r \ln r\bigr)$ via Baker–Harman–Pintz (2001), ruling out all powerful sets with $r \le (0.475 - \varepsilon)\frac{\ln n_1}{\ln\ln n_1}$; explicit $r = 4$ cutoff $n_1 < e^{3001}$ via Dusart (2018) $k=4$. | **Theorem 3 below** (`GeneralREffective.lean` + 80-digit `iv`) |
| Arbitrary $S$, starting index $m = \min S$ | **Positive-Density Exclusion** | $\mathcal{F}_k$ has exact density $\frac{k-1}{k}\ln 2$; $\mathcal{E}_2$ has exact density $\frac{1}{4}$; all-exponent $G(m) = 1$ has unconditional positive lower density. | Paper 1 Thms 1–3 + Paper 2 (`v3.0.0`) Thms 1–3 |
| Variable-$r$ large top gap (under ABC) | **Conditionally Solved** | Under ABC, finitely many $k$-th powers with $n_r - n_{r-1} \ge (1/k + \delta) n_r$ and powerful sums with $n_r - n_{r-1} \ge (1/2 + \delta) n_r$; sharp clustering barriers block all 3 bipartitions when $n_r - n_{r-1} \ll n_r$. | `ABCBoundary.lean` + `MILESTONES_2_3_4_REPORT.md` §2 |
| Complete finite search | **Exhaustive** | All $k \ge 2$ perfect powers for $N \le 45$ (**19** total, max index 15); all powerful numbers for $N \le 26$ (**26** total, max index 15). | Sealed `compute/` (`v3.2.1`, 7 SHA-256) |

---

## Theorem 1: Unconditional Complete Classification of All 3-Term $k$-th Powers ($n_1 \ge 2$, $k \ge 3$)

**Theorem 1.** *For every integer $k \ge 3$ and all integers $2 \le n_1 < n_2 < n_3$, the equation*
$$
n_1! + n_2! + n_3! = y^k \qquad (y \in \mathbb{N})
$$
*has **exact solution set** $\{(2, 3, 4, 2, 5),\; (2, 3, 5, 2, 7)\}$, corresponding to $2!+3!+4! = 32 = 2^5$ and $2!+3!+5! = 128 = 2^7$. In particular:*
1. *The shifted-factorial cube equation $8 + n! = y^3$ has **zero integer solutions** for all $n \ge 4$.*
2. *The full equation $2! + 3! + n! = y^k$ ($n \ge 4$, $k \ge 2$) is **100% solved unconditionally for every exponent $k \ge 2$**: its only perfect-power solutions are $(4, 2^5)$ and $(5, 2^7)$.*

### Proof

By Paper 1 (`v2.0.0`, Theorem 5), every powerful (hence every $k$-th power, $k \ge 2$) 3-term factorial sum with $2 \le n_1 < n_2 < n_3$ satisfies $(n_1, n_2) \in \{(2, 3), (4, 5)\}$. By `ShiftedTails.lean`:
- `oneFourFour_add_factorial_not_pow_of_ge_three` rules out $4! + 5! + n_3! = 144 + n_3! = y^k$ for all $n_3 \ge 6$ and all $k \ge 3$;
- `eight_add_factorial_pow_complete_ne_three` classifies $2! + 3! + n_3! = 8 + n_3! = y^k$ for all $n_3 \ge 4$ and all $k \ge 2$ with $k \neq 3$, leaving only $(4, 2^5)$ and $(5, 2^7)$.

It therefore remains solely to prove that **$8 + n! = y^3$ has no solutions for $n \ge 4$**.

**Step 1 (Algebraic Cyclotomic Splitting — Machine-Checked in `CubeTailClosure.lean`).**  
Assume $8 + n! = y^3$ with $n \ge 8$. Then $y > 2$ and
$$
n! = y^3 - 8 = (y - 2)(y^2 + 2y + 4) \qquad (\texttt{cube\_tail\_factorization}).
$$
- **General odd-prime splitting (`cyclotomic_prime_dvd_pred`):** For any primes $q, p$ with $p \nmid q b$, if $p \mid \sum_{i=0}^{q-1} y^i b^{q-1-i}$, then $y b^{-1} \in (\mathbb{Z}/p\mathbb{Z})^\times$ has exact multiplicative order $q$, forcing $q \mid (p - 1)$.
- Specializing to $q = 3, b = 2$ (`not_dvd_quad_of_mod_six_eq_five`): every prime $p \equiv 5 \pmod 6$ satisfies $p \nmid (y^2 + 2y + 4)$, hence $p^{v_p(n!)} \mid (y - 2)$ (`cube_tail_mod_six_five_pow_dvd`).
- At $p = 2$ (`cube_tail_two_pow_dvd`): $2 \mid y \implies y = 2z \implies y^2 + 2y + 4 = 4(z^2 + z + 1)$ with $z^2 + z + 1$ odd, so $v_2(y^2 + 2y + 4) = 2$ and $2^{v_2(n!) - 2} \mid (y - 2)$.
- At $p = 3$ (`cube_tail_three_pow_dvd`): $3 \mid (y - 2) \implies y = 3m + 2 \implies y^2 + 2y + 4 = 3(3m^2 + 6m + 4)$, so $v_3(y^2 + 2y + 4) = 1$ and $3^{v_3(n!) - 1} \mid (y - 2)$.
- Combining pairwise coprime prime powers (`cube_tail_divisor_le`):
  $$
  D(n) := 2^{v_2(n!) - 2} \cdot 3^{v_3(n!) - 1} \cdot \prod_{\substack{p \le n \\ p \equiv 5 \pmod 6}} p^{v_p(n!)} \;\le\; y - 2 \;<\; (n! + 8)^{1/3}.
  $$
- Since $v_2(n!) - 2 \ge \lfloor n/2 \rfloor$ for all $n \ge 8$ and $v_p(n!) \ge \lfloor n/p \rfloor$, taking logarithms and applying the exact double-sum identity (`sum_floor_div_log_eq_sum_chebyshevThetaMod32`) yields (`cube_tail_log_bound`):
  $$
  (v_3(n!) - 1)\ln 3 + \sum_{k=1}^{n} \theta\!\left(\left\lfloor \frac{n}{k} \right\rfloor; 3, 2\right) \;\le\; \frac{1}{3}\ln(n! + 8),
  $$
  where $\theta(x; 3, 2) = \sum_{\substack{p \le x \\ p \equiv 2 \pmod 3}} \ln p$.

**Step 2 (Explicit Analytic Contradiction for ALL $n \ge 20{,}000$ — Verified in 80-Digit Interval Arithmetic).**  
By Bennett–Martin–O'Bryant–Rechnitzer (2018, *Illinois J. Math.* 62, arXiv:1802.00085):
- **Theorem 1.6** ($q = 3, a = 2$, $x_2(3) = 4 \cdot 10^{13}$): $|\theta(y; 3, 2) - y/2| \le 2.072\sqrt{y}$ for all $1 \le y \le 4 \cdot 10^{13}$.
- **Theorem 1.2** ($q = 3, a = 2$, $c_0(3) = 1/840$, $x_0(3) = 8 \cdot 10^9$): $|\theta(y; 3, 2) - y/2| < \frac{y}{840\ln y}$ for all $y \ge 8 \cdot 10^9$.

Since $8 \cdot 10^9 < 4 \cdot 10^{13}$ and $\frac{1}{2} - \frac{1}{840\ln(4\cdot 10^{13})} > 0.499962 > 0.4999$, both ranges merge into the **universal lower bound**
$$
\theta(y; 3, 2) \ge 0.4999\, y - 2.072 \sqrt{y} \qquad (\forall y \ge 1).
$$
For $n \ge 20{,}000$, set $K = \lfloor n / 18 \rfloor \ge 1{,}111$. For $1 \le k \le K$, $n/k \ge 18$ makes every summand strictly positive ($\ge 0.207$). Using $\sum_{k=1}^K \frac{1}{k} > \ln(K+1) > \ln(n/18)$, $\sum_{k=1}^K \frac{1}{\sqrt{k}} < 2\sqrt{n/18}$, and $v_3(n!) - 1 \ge \lfloor n/3 \rfloor + \lfloor n/9 \rfloor - 1 > \frac{4}{9}n - 3$:
$$
\frac{\ln D(n)}{n} > 0.4999 \ln n - \left(0.4999\ln 18 + \frac{2.072\sqrt{2}}{3} - \frac{4\ln 3}{9}\right) - \frac{3\ln 3}{n}.
$$
Meanwhile $\ln(n! + 8) < n\ln n - n + \ln(n + 1) + 2$, so
$$
\frac{\ln(n! + 8)}{3n} < \frac{1}{3}\ln n - \frac{1}{3} + \frac{\ln(n + 1) + 2}{3n}.
$$
The difference is strictly increasing for all $n \ge 20{,}000$, and 80-digit outward-rounded interval arithmetic (`experiments/verify_boundary_constants.py`) verifies at $n = 20{,}000$:
$$
\frac{\ln D(20000)}{20000} \ge 3.017213755 > 2.968027576 \ge \frac{\ln(20000! + 8)}{60000}
\qquad (\text{strict margin } \ge 0.049186 > 0).
$$
Hence **no solution exists for any $n \ge 20{,}000$**.

**Step 3 (Deterministic Finite Closure for $4 \le n \le 1{,}000{,}000$).**  
Our deterministic 22-prime C11 Euler-criterion sieve (`experiments/shifted_tails_sieve.c` + `experiments/shifted_tails_1e6_summary.json`, cross-checked against exact big-int cube roots for $n \le 200$) proves **zero solutions** to $8 + n! = y^3$ in $4 \le n \le 1{,}000{,}000$ — a **$50\times$ safety overlap** above $N_0 = 20{,}000$. $\square$

*(Remark: The same `cyclotomic_prime_dvd_pred` mechanism shows that for every odd prime $q \ge 3$ and every integer $b \ge 1$, the shifted power equation $b^q + n! = y^q$ has only finitely many solutions, since primes $p \not\equiv 1 \pmod q$ carry logarithmic weight $\frac{q-2}{q-1} n \ln n > \frac{1}{q} n \ln n$.)*

---

## Theorem 2: Hereditary Prefix-Locking Theorem (Exact Law of Arbitrary-Length Tails)

Formalized completely unconditionally in [`lean/Erdos1108Certs/PrefixLocking.lean`](../lean/Erdos1108Certs/PrefixLocking.lean) (zero `sorry`, zero analytic input):

**Theorem 2.** *Let $P \subset \mathbb{N}_{\ge 1}$ be any nonempty finite prefix with sum $c = F(P) = \sum_{a \in P} a!$.*
1. **Powerful Hereditary Law (`not_powerful_of_prefix_not_powerful`):** *If $c$ is **not powerful**, then there exists a prime $p$ with $v_p(c) = 1$ such that for **every** disjoint finite suffix $T \subset [2p, \infty)$ of arbitrary cardinality, $F(P \sqcup T)$ is **never powerful**.*
2. **$k$-th Power Hereditary Law (`not_pow_of_prefix_not_pow`):** *For any $k \ge 2$, if $c$ is **not a $k$-th power**, then there exists a prime $p \mid c$ with $k \nmid v_p(c)$ such that for **every** disjoint finite suffix $T \subset [p(v_p(c) + 1), \infty)$ of arbitrary cardinality, $F(P \sqcup T)$ is **never a $k$-th power**.*
3. **All-Exponent Prefix Locking (`pow_exponent_dvd_prefixGcd`, `not_perfectPower_of_prefixGcd_eq_one`):** *Let $G_{\text{pref}}(P) := \gcd_{p \mid c} v_p(c)$. Whenever every $t \in T$ satisfies $t \ge \max_{p \mid c} p(v_p(c) + 1)$, every exponent $k$ with $F(P \sqcup T) = y^k$ must satisfy $k \mid G_{\text{pref}}(P)$. In particular, if $c > 1$ is not a perfect power ($G_{\text{pref}}(P) = 1$), then $F(P \sqcup T)$ is never a perfect power for **any** $k \ge 2$.*
4. **Immediate Concrete Applications:**
   - `prefix_one_two_not_powerful_of_ge_six`: $F(\{1, 2\} \cup T) = 3 + F(T)$ is **never powerful** for any $T \subset [6, \infty)$;
   - `prefix_one_two_three_not_pow_of_ge_three`: $F(\{1, 2, 3\} \cup T) = 9 + F(T)$ is **never a $k$-th power** for any $k \ge 3$ and any $T \subset [9, \infty)$.

**Structural Meaning:** Every infinite sequence of powerful (resp. $k$-th power) factorial sums $P \sqcup T_j$ sharing a fixed prefix $P$ with $\min T_j \to \infty$ **must begin with a powerful (resp. $k$-th power) prefix sum $F(P)$**. This explains algebraically why $\{1\} \mapsto 1$, $\{2,3\} \mapsto 8$, $\{4,5\} \mapsto 144$, and $\{1,2,3\} \mapsto 9$ are the exact portals through which infinite shifted-factorial tails can escape local $p$-adic locking.

---

## Theorem 3: Quantitative General-$r$ Effective Bounds (Strengthening Brindza–Erdős 1991)

Brindza and Erdős (1991) proved that every powerful $r$-term factorial sum with $n_1 < \dots < n_r$ satisfies $n_1 \ll_r 1$. Combining our machine-checked arbitrary-$r$ prime-locking engine in [`lean/Erdos1108Certs/GeneralREffective.lean`](../lean/Erdos1108Certs/GeneralREffective.lean) (`general_r_next_term_bound`, `general_r_prime_dvd_final_cofactor`, `general_r_log_cofactor_le`, `general_r_not_powerful_of_theta_gt`) with prime-in-short-interval bounds yields **completely elementary, explicit quantitative upper bounds on $n_1$ as a function of $r$ — and excludes powerful sets even when $r$ grows with $n_1$**:

### Induction Recurrence
Suppose $S = \{n_1 < n_2 < \dots < n_r\}$ has $n_1 \ge 2$ and $F(S)$ is powerful, and suppose $\vartheta(X + H) - \vartheta(X) \ge c_1 H$ holds for all $X \ge n_1/2$ and $H \ge H_0(n_1)$.
1. At step $j = 1$: the smallest prime $p_1 > n_1/2$ satisfies $p_1 - n_1/2 \le H_0(n_1)$, and `general_r_next_term_bound` forces $n_2 < 2p_1$, hence $D_2 := n_2 - n_1 \le 2 H_0(n_1)$.
2. At each step $2 \le j \le r - 1$: writing $S_{\le n_j}$ and $A_j = F(S_{\le n_j})/n_1! \le j \cdot n_j^{n_j - n_1}$, every prime $q \in (n_j/2, p_j)$ below the smallest prime $p_j \in (n_j/2, n_1]$ not dividing $A_j$ must divide $A_j$. Hence
   $$
   \vartheta(p_j - 1) - \vartheta(n_j/2) \le (n_j - n_1)\ln n_j + \ln j.
   $$
   By `general_r_next_term_bound`, $n_{j+1} < 2p_j$, yielding the explicit geometric recurrence
   $$
   D_{j+1} \le \left(1 + \frac{2\ln n_j}{c_1}\right) D_j + 2 H_0(n_1) + \frac{2\ln j}{c_1} + 2.
   $$
3. At step $r$: `general_r_not_powerful_of_theta_gt` forces $\vartheta(n_1) - \vartheta(n_r/2) \le D_r \ln n_r + \ln r$, contradicting $\vartheta(n_1) - \vartheta(n_r/2) \ge \frac{1}{4} n_1$ whenever $D_r \ln n_r + \ln r < \frac{1}{4} n_1$.

### Consequences
1. **Unconditional Baker–Harman–Pintz (2001) Bound ($H_0(n_1) = n_1^{0.525}$, $c_1 = 0.09$):**
   Every powerful $r$-term factorial sum with $n_1 \ge 2$ satisfies
   $$
   n_1 \le \exp\!\left(\left(\frac{40}{19} + o(1)\right) r \ln r\right) \qquad \left(\frac{40}{19} \approx 2.10526\right).
   $$
   Equivalently, **no powerful subset $S \subset \mathbb{N}_{\ge 2}$ can have cardinality**
   $$
   |S| \le (0.475 - \varepsilon)\frac{\ln(\min S)}{\ln\ln(\min S)}
   $$
   for sufficiently large $\min S$.
2. **Conditional on the Riemann Hypothesis ($H_0(n_1) = C\sqrt{n_1}\ln n_1$, $c_1 = 1/2$):**
   Improves the constant from $40/19 \approx 2.105$ to $2$, excluding all $|S| \le (0.5 - \varepsilon)\frac{\ln(\min S)}{\ln\ln(\min S)}$.
3. **Explicit $r = 4$ ($n_1 \ge 2$) Effective Bound via Dusart (2018) Theorem 4.2 ($k = 4$, $\eta_4 = 151.3$):**
   Verified in 80-digit outward-rounded interval arithmetic (`experiments/verify_boundary_constants.py`): for **every** $n_1 \ge e^{3001}$ ($\ln(n_1/2) \ge 3000$), no 4-term sum $n_1! + n_2! + n_3! + n_4!$ is powerful (normalized safety ratio $\text{LHS}/\text{RHS} \ge 1.2312\times$), using zero transcendence theory / Baker linear forms in logarithms.

---

## Summary of the Exact Irreducible Open Frontier

With Theorems 1–3, Papers 1–2, and Milestones 2–4 in place, **every remaining open case of Erdős Problem #1108** falls strictly into one of three sharply delineated classes:

1. **Quadratic Shifted-Factorial (Brocard–Ramanujan) Tails:** $c + n! = y^2$ where $c = F(P)$ is itself a perfect square ($c = 1, 9, 144, \dots$), starting with Brocard's $1 + n! = y^2$ and the unique surviving $r = 3, n_1 \ge 2$ perfect-power tail $144 + n! = y^2$ (verified unique $n = 7$ through $n \le 10^6$).
2. **Non-Power Powerful Shifted Tails:** $c + n! = a^2 b^3$ ($b > 1$ not a square/cube collapse) where $c = F(P)$ is powerful (including $1 + n!$, $8 + n!$, $144 + n!$).
3. **High-Cardinality Clustered Subsets:** Variable-length sets $S$ with $|S| \gg \frac{\ln(\min S)}{\ln\ln(\min S)}$ and small top gap $n_r - n_{r-1} < (1/k + \delta) n_r$, where our Milestone 3 analysis proves that even standard 3-term ABC hits a simultaneous all-bipartitions clustering barrier.
