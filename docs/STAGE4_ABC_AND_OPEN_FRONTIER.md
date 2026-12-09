# Stage 4: Conditional $abc$ Finiteness Results and the Four-Part Unsolved Frontier of Erdős Problem #1108

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Zenodo Concept DOI:** [`10.5281/zenodo.24953012`](https://doi.org/10.5281/zenodo.24953012)

---

## 1. Explicit Statement of the $abc$ Hypothesis

All conditional results in Section 2 assume the standard $abc$ conjecture:

> **Hypothesis ($abc$ Conjecture).** For every real $\varepsilon > 0$, there exists a constant $C(\varepsilon) > 0$ such that for all positive integers $a, b, c$ with $\gcd(a, b) = 1$ and $a + b = c$,
> $$
> c \;\le\; C(\varepsilon)\, \operatorname{rad}(a b c)^{1 + \varepsilon},
> $$
> where $\operatorname{rad}(n) \coloneqq \prod_{p \mid n} p$ denotes the product of distinct prime divisors of $n$.

Throughout, for a nonempty finite subset $S = \{n_1 < n_2 < \dots < n_r\} \subset \mathbb{N}_{\ge 1}$, we write $F(S) \coloneqq \sum_{i=1}^r n_i!$.

---

## 2. Conditional Finiteness Theorems Under $abc$

### Theorem 2.1 (Conditional Gap Finiteness — Top Gap and Arbitrary Internal Gap)
Assume the $abc$ conjecture. Fix a real number $\kappa \ge 2$ and a real margin $\delta > 0$. Then there are only **finitely many** finite subsets $S = \{n_1 < n_2 < \dots < n_r\} \subset \mathbb{N}_{\ge 1}$ (of **arbitrary** cardinality $r \ge 2$) such that:
1. $S$ has at least one adjacent index gap satisfying
   $$
   n_{j+1} - n_j \;\ge\; \left(\frac{1}{\kappa} + \delta\right) n_r
   \qquad \text{for some } 1 \le j \le r - 1;
   $$
2. the radical of $F(S)$ obeys $\operatorname{rad}(F(S)) \le F(S)^{1/\kappa}$ (in particular, this holds whenever $F(S) = y^k$ is a $k$-th power with $k \ge \kappa$, and for $\kappa = 2$ whenever $F(S)$ is **powerful**).

**Proof.** Split $S$ at the gap index $j$ into $A \coloneqq \sum_{i=1}^j n_i!$ and $B \coloneqq \sum_{i=j+1}^r n_i!$, so $A + B = C \coloneqq F(S)$. Write $u \coloneqq n_j$, $v \coloneqq n_{j+1}$, $N \coloneqq n_r$, and $g \coloneqq \gcd(A, B)$, and set $(a, b, c) \coloneqq (A/g, B/g, C/g)$.

1. By `Erdos1108.gcd_mul_rad_div_le` (machine-checked in [`ABCBoundary.lean`](../lean/Erdos1108Certs/ABCBoundary.lean)), $g \operatorname{rad}(a) \le A < 2 u!$.
2. Writing $B = v! Q$ with $Q = \sum_{i=j+1}^r n_i! / v! < 2 N! / v!$, every prime dividing $v!$ is at most $v$, so
   $$
   \operatorname{rad}(b) \le \operatorname{rad}(B) \le e^{\vartheta(v)} Q \le 2 e^{O(N)} \frac{N!}{v!}.
   $$
3. Since $c \mid C$, $\operatorname{rad}(c) \le \operatorname{rad}(C) \le C^{1/\kappa} \le (2 N!)^{1/\kappa}$.

Applying the $abc$ conjecture to the coprime triple $a + b = c$ and multiplying by $g$ yields
$$
N! \le C = g c \le C(\varepsilon)\, g \operatorname{rad}(a b c)^{1 + \varepsilon}
\le C(\varepsilon)\, \bigl(g \operatorname{rad}(a) \operatorname{rad}(b) \operatorname{rad}(c)\bigr)^{1 + \varepsilon}
\ll_\varepsilon \left(e^{O(N)}\, N!\, \frac{u!}{v!}\, (N!)^{1/\kappa}\right)^{1 + \varepsilon}.
$$
Now $\ln(v!/u!) = \sum_{t = u+1}^v \ln t = (v - u)\ln N - \sum_{t = u+1}^v \ln(N/t) \ge (v - u)\ln N - N$, because $\sum_{t=1}^N \ln(N/t) \le N$. Using $v - u \ge (1/\kappa + \delta) N$ and Stirling's estimate $\ln N! = N\ln N + O(N)$, the logarithm inside parentheses is at most
$$
\left(1 + \frac{1}{\kappa} - \left(\frac{1}{\kappa} + \delta\right)\right) N \ln N + O(N) = (1 - \delta) N \ln N + O(N).
$$
Choosing $\varepsilon \coloneqq \delta / 2$ yields $N \ln N \le (1 - \delta)(1 + \delta/2) N \ln N + O_\delta(N) = (1 - \delta/2 - \delta^2/2) N \ln N + O_\delta(N)$, which bounds $N = n_r \ll_{\delta, \kappa} 1$ independently of $r$. Since $S \subseteq \{1, \dots, N\}$, only finitely many subsets $S$ exist. $\blacksquare$

*(Note: Setting $j = r - 1$ recovers the top-gap theorem $n_r - n_{r-1} \ge (1/\kappa + \delta) n_r$ from `docs/MILESTONES_2_3_4_REPORT.md` §2.1.)*

### Corollary 2.2 (Fixed-Cardinality High-Exponent Finiteness Under $abc$)
Assume the $abc$ conjecture. For every fixed integer $r \ge 2$ and every integer $k \ge r$, there are only **finitely many** $r$-term subsets $S \subset \mathbb{N}_{\ge 1}$ ($|S| = r$) such that $F(S)$ is a $k$-th power.

**Proof.** Every $k$-th power ($k \ge 2$) is powerful, so Brindza–Erdős (1991, Theorem 1) bounds the smallest index $n_1 \ll_r 1$. By the pigeonhole principle, the $r - 1$ adjacent gaps sum to $n_r - n_1 = n_r - O_r(1)$, so at least one adjacent gap satisfies
$$
n_{j+1} - n_j \;\ge\; \frac{n_r - O_r(1)}{r - 1}.
$$
Since $k \ge r > r - 1$, fixing $\delta \coloneqq \frac{1}{2}\bigl(\frac{1}{r - 1} - \frac{1}{k}\bigr) > 0$ gives $n_{j+1} - n_j \ge (1/k + \delta) n_r$ for all sufficiently large $n_r$. Theorem 2.1 then bounds $n_r \ll_{r, k} 1$. $\blacksquare$

### Corollary 2.3 (Finiteness of Scaled Brocard–Ramanujan Equations Under $abc$)
Assume the $abc$ conjecture. For every fixed positive integer $C$, the consecutive-product equation $n! = C a(a + 1)$ has only **finitely many** integer solutions $(n, a)$. In particular, both Brocard's equation $1 + n! = y^2$ ($C = 4$) and the sole remaining $r = 3, n_1 \ge 2$ square tail $144 + n! = y^2$ ($C = 576$, Lean 4 `shifted_brocard_reduction_144`) have only finitely many solutions.

**Proof.** Direct application of $abc$ to $(1, a, a + 1)$ gives $a + 1 \ll_\varepsilon \operatorname{rad}(a(a + 1))^{1 + \varepsilon} \le e^{(1 + \varepsilon)\vartheta(n)} = e^{O(n)}$, contradicting $\ln(a + 1) \ge \frac{1}{2}\ln(n!/C) = \frac{1}{2} n \ln n + O_C(n)$ for large $n$ (also a special case of Theorem 2.1 with fixed prefix $c = C/4$). $\blacksquare$

### 2.4 Technical Boundary of 3-Term $abc$ on Clustered Indices
Theorem 2.1 requires a fixed positive saving $\delta > 0$ in the exponent of the radical bound. When indices cluster ($n_{j+1} - n_j \ll n_r$), standard 3-term $abc$ splits lose this saving:
- On $S_N = \{1, N - 1, N\}$ ($N \ge 6$ composite), `ABCBoundary.lean` machine-checks $N \mid (N - 1)!$ (`dvd_pred_factorial_of_composite`) and $\gcd(1 + (N - 1)!, N!) = 1$ (`coprime_one_add_pred_factorial_factorial`). Thus the canonical split $A = 1 + (N - 1)!$, $B = N!$ is already primitive, and $\operatorname{rad}(A B) \le A e^{\vartheta(N)}$ has logarithm $(1 + o(1))\ln C$ (reaching $\ln\operatorname{rad}(AB) > \ln C$ whenever $1 + (N - 1)!$ is squarefree).
- On $S_N = \{1, M, 2M\}$, all three nontrivial bipartitions have summand-radical bounds of logarithmic size $\ge \frac{1}{2}\ln C - O(M)$, so substituting only $\operatorname{rad}(C) \le \sqrt{C}$ leaves zero fixed exponent saving.
- The finite factorization audit in [`experiments/abc_clustering_summary.json`](../experiments/abc_clustering_summary.json) records exact summand radicals for $N \le 26$ (top-clustered) and $N \le 22$ (balanced). *(As clarified in `abc_clustering_audit.py`: the historical `hypothetical_q_k2_upper` field uses the original sum $C$ in the numerator and inserts the upper bound $\frac{1}{2}\ln C$ for $\ln\operatorname{rad}(C)$ in the denominator; for primitive splits its unrounded value is therefore a lower bound on quality when that radical bound applies.)*

---

## 3. Honest Taxonomy of the Four Unsolved Frontiers of Erdős Problem #1108

Distinguishing clearly between what is proved (Tier 1–3) and what remains genuinely open, the remaining global problem splits into **four distinct open frontiers** (note that **$n_1 = 1,\; r \ge 3$** is separated explicitly from the **$r = 2$ Brocard wall**):

| # | Open Regime | Representative Equations | Current Status (Unconditional vs. Conditional) | Why Existing Methods Stop Here |
|---|---|---|---|---|
| **1** | **Quadratic Brocard–Ramanujan shifted tails** ($r = 2$ with $n_1 = 1$, and $r = 3$ square tail) | $1 + n! = y^2$ ($n \ge 2$); $4! + 5! + n! = 144 + n! = y^2$ ($n \ge 6$, equiv. $576 a(a+1) = n!$) | **Open unconditionally.** Unique known $n \ge 6$ solution for $144+n!=y^2$ is $n = 7$ ($72^2$, verified deterministically through $n \le 10^6$ on `main`, and $2 \times 10^8$ in Draft PR #8). **Finite under $abc$** (Corollary 2.3). | Algebraically equivalent to $C a(a+1) = n!$. Valuation locking fails because $F(P)$ is already a square; no unconditional Diophantine method resolves Brocard's equation. |
| **2** | **Non-power powerful shifted tails** ($c + n! = a^2 b^3$, $b > 1$) | $1 + n!$, $8 + n!$, $144 + n!$ (and general powerful fixed prefixes $c = F(P)$) | **Open unconditionally** (even for $8 + n!$, where **all** pure powers $y^k$, $k \ge 2$, are completely solved unconditionally!). **Finite under $abc$** (Theorem 2.1 with $\kappa = 2$). | Cyclotomic factoring ($y^3 - 8$) requires a pure $k$-th power; for $a^2 b^3$ with $b > 1$ neither square nor cube valuation locking eliminates $b$. |
| **3** | **Multi-term sums with $n_1 = 1$ and $r \ge 3$** ($1! + n_2! + \dots + n_r!$) | $1 + n_2! + n_3! = y^k$ (note nontrivial cube $1!+2!+4!=27=3^3$); $1 + n_2! + \dots + n_r!$ powerful | **Open unconditionally** (even for $r = 3$, $k \ge 3$!). Under $abc$, **finite for all $k \ge r$** (Corollary 2.2), but $k = 2$ (and powerful sums) with clustered $n_2, \dots, n_r$ remain open even under 3-term $abc$. | Structurally distinct from Brocard's $r = 2$ wall: (a) valuation locking at $m = 1$ fails completely since $m + 1 = 2$ has $v_2(1!) = 0$, so Paper 1 Thm 5 ($n_1 \ge 2$) does not apply; (b) unlike $1 + n! = y^k$ ($k \ge 3$, solved by Erdős–Obláth / Pollack–Shapiro), $r \ge 3$ breaks two-term cyclotomic factorization. Partial control exists only for fixed prefixes via `PrefixLocking.lean` (e.g. $\{1,2\} \cup T$ for $T \subseteq [6,\infty)$ and $\{1,2,3\} \cup T$ for $T \subseteq [9,\infty), k \ge 3$). |
| **4** | **High-cardinality top-clustered subsets** ($r \to \infty$, $n_r - n_{r-1} \ll n_r$) | Large $r$, all adjacent gaps $< (1/\kappa) n_r$, starting index $m$ in the density-$0$ exceptional set of $G(m) \neq 1$ | **Open both unconditionally and under 3-term $abc$.** | Valuation locking at $m$ fails on the density-$0$ set where $G(m) \neq 1$ (e.g. $m + 1$ prime or $m = 1$); Brindza–Erdős effective bounds require $r \ll \ln m / \ln\ln m$; and clustered gaps destroy the exponent saving of any single 3-term $abc$ split (§2.4), requiring higher-order $S$-unit / Subspace methods. |

---

### Summary of Proven Coverage vs. Open Frontier
- **Unconditionally complete classifications (Tier 1–3):** $r = 1$; $r = 2, n_1 \ge 2$ (all powerful); $r = 2, n_1 = 1, k \ge 3$ (Erdős–Obláth & Pollack–Shapiro); $r = 3, n_1 \ge 2, k \ge 3$ (exact solutions $(2,3,4;2^5)$ and $(2,3,5;2^7)$, including $8 + n! = y^3$ zero solutions); finite exhaustive searches $N \le 45$ (all powers) and $N \le 26$ (all powerful); Lean 4 finite closures $N \le 15$ (squares) and $N \le 12$ (powerful).
- **Density-1 all-exponent exclusion (Tier 2, pending independent human peer review):** Conjecture 4.1 ($\operatorname{dens}\{m : G(m) = 1\} = 1$, [`docs/CONJECTURE_41_PROOF.md`](CONJECTURE_41_PROOF.md)) excludes natural density $1$ of starting indices $m$ simultaneously across all $k \ge 2$ and all cardinalities $r \ge 1$; however, **density $0$ does not imply finiteness**, and all four open frontiers above reside inside that density-$0$ exceptional set.
