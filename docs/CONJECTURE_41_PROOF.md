# Proposed Analytic Proof of Conjecture 4.1: Natural Density $1$ for Simultaneous All-Exponent Exclusion $G(m) = 1$ in Erdős Problem #1108

> **Review & Evidence Tier Status:** This document presents a **proposed, self-contained analytic proof (Tier 2, pending independent peer review)** of Conjecture 4.1. Its five local exact integer identities and modular reductions are machine-checked in Lean 4 ([`TwoScaleDensityOne.lean`](../lean/Erdos1108Certs/TwoScaleDensityOne.lean), Tier 1), while the analytic steps (second-moment Chebyshev, well-spaced pair filter, Erdős–Turán discrepancy, block summation, fixed-$q$ joint equidistribution in Appendix A, and base-digit-sum equality bound in Appendix B) are paper proofs that have **not** been formalized in Lean 4 and await independent mathematical refereeing.

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Zenodo Concept DOI:** [`10.5281/zenodo.24953012`](https://doi.org/10.5281/zenodo.24953012)

---

## 1. Main Theorem and Corollary

For each integer $m \ge 1$, define the minimal-index factorial-valuation gcd
$$
G(m) \coloneqq \gcd\bigl\{v_p(m!) : p \text{ prime},\; p \mid (m + 1)\bigr\},
$$
with the convention $G(m) = 0$ if and only if $m + 1$ is prime (since then $v_{m+1}(m!) = 0$).

By the machine-checked theorem `Erdos1108.not_perfectPower_of_gcd_val_eq_one` ([`GeneralPowerLocking.lean`](../lean/Erdos1108Certs/GeneralPowerLocking.lean)), whenever $G(m) = 1$, **no** nonempty finite subset $S \subset \mathbb{N}_{\ge 1}$ with $\min S = m$ (regardless of cardinality $|S|$ or choice of larger indices) has factorial sum $F(S) = \sum_{n \in S} n!$ equal to a $k$-th power $y^k$ for **any** exponent $k \ge 2$ simultaneously.

In Paper 1 (`v2.0.0`, Conjecture 4.1), we conjectured that $\{m \ge 1 : G(m) = 1\}$ has natural density $1$. In Paper 2 (`v3.0.0`, Theorem 2), small-prime coprime-base exponential sums established density $1$ for simultaneous exclusion over $2 \le k \le K(X)$ whenever $K(X)=o(\sqrt{\ln X/\ln\ln X})$. In `v4.1` ([`docs/G1_POSITIVE_DENSITY_PROOF.md`](G1_POSITIVE_DENSITY_PROOF.md)), switching to the top two prime factors of $m+1$ yielded a lower density $> 61.4\%$.

Here we present a self-contained two-scale analytic proof closing the remaining $61.4\% \to 100\%$ gap (using zero sieve theorems and requiring no restriction on $q \mid (p_i - 1)$):

### Theorem (Conjecture 4.1 — Tier 2 Paper Proof, Pending Independent Review)
$$
\lim_{X \to \infty} \frac{\#\bigl\{1 \le m \le X : G(m) = 1\bigr\}}{X} = 1.
$$

### Corollary (Density-$1$ Simultaneous All-Exponent Exclusion for Erdős Problem #1108)
$$
\lim_{X \to \infty} \frac{1}{X} \#\Bigl\{1 \le m \le X : \forall S \subset \mathbb{N}_{\ge 1} \text{ finite nonempty with } \min S = m,\; \sum_{n \in S} n! \text{ is not a perfect power}\Bigr\} = 1.
$$

The later [offset sieve](OFFSET_SIEVE.md) strengthens the bound for possible minima to $O(X\exp(-c(\log X)^{1/3}))$ for some $c>0$, using several offsets. It does not address the gcd restricted to primes dividing $m+1$.

An independent [proof using nearby prime multiples](COMPLETE_BOUNDARY_THEOREMS.md#density-one-exclusion-by-nearby-prime-multiples) gives this corollary with at most $O(X/(\ln X)^{1/250})$ exceptional minima. It allows several offsets after $m$ and leaves the statement about $G(m)$ above subject to its own proof.

> **Honest Scope Boundary:** Even once independently verified, this theorem does **not** resolve the global finiteness questions of Erdős Problem #1108. Density-$0$ families of starting indices still contain the irreducible open frontiers: (i) Brocard-type equations ($1 + n! = y^2$ and $144 + n! = y^2$), (ii) multi-term sums with $n_1 = 1$ and $r \ge 3$, and (iii) high-cardinality top-clustered subsets ($r \to \infty$).

---

## 2. Conceptual Idea: Two Polylogarithmic Prime Bands

The fixed-base estimate in Paper 2 gives a bound of order $\exp(-c\ln X/q^2)$ for the normalized exponential sums. Summing that bound over $q$ controls a window at the scale $\sqrt{\ln X/\ln\ln X}$, with a suitably small constant. A single large prime can give a leading proportion $1/q$ in a block count. The sum of these leading proportions over primes $Q_0 < q \le (\ln X)^2$ is $\ln\ln\ln X + O_{Q_0}(1)$ by Mertens' second theorem.

Using **two separated polylogarithmic prime bands** $p_2 \in I_j = [L_j, L_j^{1.2}]$ and $p_1 \in J_j = [L_j^{1.5}, L_j^{1.7}]$ (with $L_j = (\ln X)^{50 \cdot 4^j}$) resolves both issues at once:
1. Each block $B_M$ starts at $Mp_1^2$. Among its $T(M)$ candidates satisfying $p_1p_2\mid m+1$, the first is $m_0(M)$. Legendre's formula gives the exact value $v_{p_1}(m(t)!)=v_{p_1}(m_0(M)!)+tp_2$. The hits lie in one residue class $t\equiv t_0(M)\pmod q$, so their proportion among the $T(M)$ candidates is $1/q+O(1/T(M))=1/q+O(p_2/p_1)$.
2. Partitioning $s$ into chunks $C_{M,u}$ of length $S_0 = \lfloor (\ln X)^6 \rfloor$ with chunk start $m_{M, u} = m_0(M) + (t_0(M) + q u S_0) p_1 p_2$ and $c_0 = \lfloor m_{M,u}/p_2 \rfloor \bmod p_2$, on every chunk without a carry past $p_2^3$, Legendre's formula gives an **exact affine-floor identity** $v_{p_2}(m'(s')!) = v_{p_2}(m_{M, u}!) + q p_1 s' + \lfloor (c_0 + q p_1 s')/p_2 \rfloor$ over $\mathbb{N}$. The linear term $q p_1 s'$ vanishes identically modulo $q$, reducing $q \mid v_{p_2}(m'(s')!)$ to the **exact rational rotation** $\{c_0/(q p_2) + (p_1/p_2) s'\} \in [r_0/q, (r_0+1)/q)$, where **$q$ cancels from the slope $p_1/p_2$**.
3. For a *well-spaced* pair, Erdős–Turán gives at most $2S_0/q$ hits per carry-free chunk. After adding the other chunks, the leading upper-bound term is $2X/(p_1p_2q^2)$ and the error is $O(X/[p_1p_2(\ln X)^7])+O(S_0qp_1)$. Summing over $Q_0<q\le(\ln X)^2$ gives $O(X/[p_1p_2Q_0])$ from the leading term and errors $O(X/[p_1p_2(\ln X)^5])+O(p_1(\ln X)^{10})$. The second error sums to $o_K(X)$ over the prime pairs, as shown in Step 5.
4. Every element of any *carry-hit* chunk automatically lies in a narrow band $[0, \Delta) \cup [p_2^3 - \Delta, p_2^3) \pmod{p_2^3}$ ($\Delta = S_0 q p_1 p_2$), bounded directly by CRT with **zero correlation assumptions** between $t_0(M)$, $u$, and $M \bmod p_2^3$.

---

## 3. Machine-Checked Local Algebraic Lemmas (Lean 4, Tier 1)

The five exact integer identities and modular reductions used in Steps 3–4 are formally verified with zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]` in [`lean/Erdos1108Certs/TwoScaleDensityOne.lean`](../lean/Erdos1108Certs/TwoScaleDensityOne.lean) (depending on `legendreTail_eq_add_div` and `factorization_factorial_eq_div_add_tail` in [`TwoLargePrimeDensity.lean`](../lean/Erdos1108Certs/TwoLargePrimeDensity.lean)):

| Lean 4 Declaration | Exact Statement | Role in Proof |
| :--- | :--- | :--- |
| `val_shift_p1_block_exact` | $m_0 \bmod p_1^2 + t p_1 p_2 < p_1^2 \implies v_{p_1}((m_0 + t p_1 p_2)!) = v_{p_1}(m_0!) + t p_2$ | Step 3 Exact Identity 1 |
| `unique_mod_of_val_shift_p1` | For primes $q < p_2$, $q \mid v_{p_1}((m_0 + t_i p_1 p_2)!)$ inside a $p_1^2$-block $\implies t_1 \equiv t_2 \pmod q$ | Step 3 uniqueness modulo $q$ |
| `val_shift_p2_block_exact` | $((m_0/p_2) \bmod p_2^2) + q p_1 s < p_2^2 \implies v_{p_2}((m_0 + s q p_1 p_2)!) = v_{p_2}(m_0!) + q p_1 s + \lfloor (c_0 + q p_1 s)/p_2 \rfloor$ | Step 3 Exact Identity 2 |
| `dvd_val_shift_p2_iff_mod_qp2` | On any carry-free chunk, $q \mid v_{p_2}((m_0 + s q p_1 p_2)!) \iff r_0 p_2 \le (c_0 + q p_1 s) \bmod (q p_2) < (r_0+1) p_2$ | Step 4 rotation equivalence |
| `carry_hit_mod_cube_band` | For $2\Delta < p_2^3$, every element $m + s' q p_1 p_2$ ($s' < S_0$) of a carry-hit chunk lies in $[0, \Delta) \cup [p_2^3 - \Delta, p_2^3) \pmod{p_2^3}$ | Step 3 zero-correlation CRT bound |

The analytic arguments in Steps 1–6 and Appendices A and B are paper proofs (Tier 2).

---

## 4. Complete 6-Step Analytic Proof

Fix an arbitrary $\varepsilon \in (0, 1)$. We prove
$$
\limsup_{X \to \infty} \frac{\#\{1 \le m \le X : G(m) \neq 1\}}{X} \le 3\varepsilon.
$$
Without loss of generality we take $X \in \mathbb{N}_{\ge 1}$ (replacing a real cutoff $X$ by $\lfloor X \rfloor$ alters ratios by $O(1/X) \to 0$). Set
$$
K \coloneqq \left\lceil \frac{100}{\varepsilon} \right\rceil, \qquad Q_0 \coloneqq \left\lceil \frac{0.06\, K}{\varepsilon} \right\rceil,
$$
and choose $z = z(\varepsilon) \ge 3$ large enough that $\prod_{p \le z}(1 - 1/p)\bigl(1 + \sum_{p \le z} \frac{1}{p-1}\bigr) \le \varepsilon / 2$.

For all sufficiently large $X$ (depending on $\varepsilon, K, Q_0, z$), define for each $j \in \{0, 1, \dots, K - 1\}$:
$$
L_j \coloneqq (\ln X)^{50 \cdot 4^j}, \qquad I_j \coloneqq \bigl[L_j,\, L_j^{1.2}\bigr], \qquad J_j \coloneqq \bigl[L_j^{1.5},\, L_j^{1.7}\bigr].
$$
Since $1.2 < 1.5 < 1.7 < 4$, all $2K$ intervals $I_0, J_0, \dots, I_{K-1}, J_{K-1}$ are **pairwise disjoint**. Moreover, for every $j < K$ and every pair of primes $(p_2, p_1) \in I_j \times J_j$,
$$
p_2 \ge (\ln X)^{50}, \qquad \frac{p_1}{p_2} \ge L_j^{0.3} \ge (\ln X)^{15}, \qquad \frac{p_2^2}{p_1} \ge L_j^{0.3} \ge (\ln X)^{15}, \qquad p_1 \le L_{K-1}^{1.7} = (\ln X)^{85 \cdot 4^{K-1}} \ll_K X^{0.001}.
$$

---

### Step 1: Almost Every $m \le X$ Hits a Band Pair (Second-Moment Chebyshev)

Let $\mathbb{P}_X$ and $\mathbb{E}_X$ denote uniform probability and expectation over $m \in \{1, \dots, X\}$. Define
$$
Z_j(m) \coloneqq \sum_{\substack{p_2 \in I_j,\; p_1 \in J_j \\ p_1, p_2 \text{ prime}}} \mathbf{1}_{p_1 p_2 \mid (m+1)}, \qquad Z(m) \coloneqq \sum_{j=0}^{K-1} Z_j(m).
$$
Let $A_j \coloneqq \sum_{p \in I_j} \frac{1}{p}$ and $B_j \coloneqq \sum_{p \in J_j} \frac{1}{p}$. By Mertens' second theorem, uniformly in $0 \le j < K$:
$$
A_j = \ln(1.2) + O\!\left(\frac{1}{\ln L_j}\right), \qquad B_j = \ln\!\left(\frac{17}{15}\right) + O\!\left(\frac{1}{\ln L_j}\right),
$$
so $A_j B_j \to c_0 \coloneqq \ln(1.2)\ln(17/15) = 0.0228199\ldots > 0.022$.

Since $\#\{1 \le m \le X : d \mid (m+1)\} = \frac{X}{d} + O(1)$ and there are at most $L_{K-1}^{2.9}$ pairs $(p_2, p_1) \in I_j \times J_j$:
$$
\mathbb{E}_X[Z] = \sum_{j=0}^{K-1} A_j B_j + O\!\left(\frac{K L_{K-1}^{2.9}}{X}\right) = c_0 K + o_K(1).
$$
For the second moment, expand $Z^2 = \sum_j Z_j^2 + \sum_{j \neq j'} Z_j Z_{j'}$:
- For $j \neq j'$, all four intervals $I_j, J_j, I_{j'}, J_{j'}$ are pairwise disjoint, so every quadruple $(p_2, p_1, p'_2, p'_1)$ consists of **four distinct primes**, giving
  $$
  \mathbb{E}_X[Z_j Z_{j'}] = A_j B_j A_{j'} B_{j'} + O\!\left(\frac{L_{K-1}^{5.8}}{X}\right).
  $$
- For $j = j'$, splitting according to whether $p_2 = p'_2$ and/or $p_1 = p'_1$ gives
  $$
  \mathbb{E}_X[Z_j^2] \le A_j B_j (1 + A_j)(1 + B_j) + O\!\left(\frac{L_{K-1}^{5.8}}{X}\right).
  $$
Subtracting $(\mathbb{E}_X[Z])^2$, all cross-terms $j \neq j'$ cancel identically up to $O_K(L_{K-1}^{5.8}/X) = o_K(1)$:
$$
\operatorname{Var}_X(Z) \le \sum_{j=0}^{K-1} A_j B_j (1 + A_j + B_j) + o_K(1).
$$
Since $c_0 = 0.0228199\ldots > 0.022$ and $c_0(1 + \ln(1.2) + \ln(17/15)) = 0.029836\ldots < 0.04$ strictly, for all sufficiently large $X$ (depending on $K$) we have $\mathbb{E}_X[Z] \ge 0.022\, K$ and $\operatorname{Var}_X(Z) \le 0.04\, K$. By Chebyshev's inequality,
$$
\mathbb{P}_X(Z = 0) \le \frac{\operatorname{Var}_X(Z)}{(\mathbb{E}_X[Z])^2} \le \frac{0.04\, K}{(0.022\, K)^2} < \frac{83}{K} < \frac{100}{K} \le \varepsilon.
$$
Thus $\mathcal{B}_1(X) \coloneqq \{1 \le m \le X : Z(m) = 0\}$ satisfies $\#\mathcal{B}_1(X) \le \varepsilon X$.

---

### Step 2: Elementary Well-Spaced Pair Filter (Zero Sieve Theorems)

Write $\|x\| \coloneqq \min_{n \in \mathbb{Z}} |x - n| \in [0, 1/2]$, and set $\delta \coloneqq (\ln X)^{-3.5}$. Call a prime pair $(p_2, p_1) \in I_j \times J_j$ **well-spaced** if
$$
\min_{1 \le k \le 2(\ln X)^2} \left\| k \frac{p_1}{p_2} \right\| \ge \delta = \frac{1}{(\ln X)^{3.5}}.
$$
Let $\mathcal{W}_j^{\mathrm{bad}}$ denote the set of non-well-spaced prime pairs in $I_j \times J_j$, and let $\mathcal{B}_{\mathrm{ws}}(X) \coloneqq \{1 \le m \le X : \exists j < K,\; \exists (p_2, p_1) \in \mathcal{W}_j^{\mathrm{bad}} \text{ with } p_1 p_2 \mid (m+1)\}$.

Fix $p_2 \in I_j$ and $1 \le k \le 2(\ln X)^2$. Since $p_2 \ge (\ln X)^{50} > 2(\ln X)^2 \ge k$, we have $\gcd(k, p_2) = 1$, and since $p_1 > p_2$ is prime, $p_1 \not\equiv 0 \pmod{p_2}$. The condition $\|k p_1 / p_2\| < \delta$ restricts $(k p_1) \bmod p_2$ to at most $2 \lfloor \delta p_2 \rfloor \le 2 \delta p_2$ nonzero residues modulo $p_2$, hence restricts $p_1 \bmod p_2$ to a set $R(p_2, k)$ of size $|R(p_2, k)| \le 2 \delta p_2$.

For each residue class $r \in R(p_2, k)$, even summing over **all** integers $n \in J_j = [L_j^{1.5}, L_j^{1.7}]$ with $n \equiv r \pmod{p_2}$ (no primality needed) gives by integral comparison:
$$
\sum_{\substack{n \in [L_j^{1.5}, L_j^{1.7}] \\ n \equiv r \pmod{p_2}}} \frac{1}{n}
\le \frac{1}{L_j^{1.5}} + \frac{1}{p_2}\int_{L_j^{1.5}}^{L_j^{1.7}} \frac{dt}{t}
= \frac{1}{L_j^{1.5}} + \frac{0.2 \ln L_j}{p_2}
\le \frac{\ln L_j}{p_2},
$$
because $p_2 \le L_j^{1.2} < L_j^{1.5}$ (and $0.8 \ln L_j \ge 1$ for large $X$). Multiplying by $|R(p_2, k)| \le 2 \delta p_2$ cancels $p_2$ completely. Summing over $1 \le k \le 2(\ln X)^2$ and then over $p_2 \in I_j$ (using $A_j \le 1$ and $\ln L_j = 50 \cdot 4^j \ln\ln X$):
$$
\sum_{j=0}^{K-1} \sum_{(p_2, p_1) \in \mathcal{W}_j^{\mathrm{bad}}} \frac{1}{p_1 p_2}
\le \sum_{j=0}^{K-1} A_j \cdot 2(\ln X)^2 \cdot 2 \delta \ln L_j
\le \frac{200 \cdot 4^K \ln\ln X}{(\ln X)^{1.5}} = o_K(1).
$$
Hence $\#\mathcal{B}_{\mathrm{ws}}(X) \le \sum_{j < K} \sum_{(p_2, p_1) \in \mathcal{W}_j^{\mathrm{bad}}} \bigl(\frac{X}{p_1 p_2} + 1\bigr) = o_K(X)$.

---

### Step 3: Block Decomposition, Exact Identities 1 & 2, and Zero-Correlation Carry-Hit Band

Fix $j < K$, a **well-spaced** prime pair $(p_2, p_1) \in I_j \times J_j$, and a prime $q \in (Q_0, (\ln X)^2]$. Notice $q \le (\ln X)^2 < (\ln X)^{50} \le p_2 < p_1$, so $q, p_2, p_1$ are three distinct primes. We bound
$$
N(X; p_2, p_1, q) \coloneqq \#\bigl\{1 \le m \le X : p_1 p_2 \mid (m+1),\; q \mid v_{p_1}(m!),\; q \mid v_{p_2}(m!)\bigr\}.
$$
Cover $[1, X]$ by $M_{\mathrm{tot}} \coloneqq \lfloor X / p_1^2 \rfloor + 1$ disjoint blocks $B_M \coloneqq [M p_1^2, (M+1) p_1^2)$ ($0 \le M < M_{\mathrm{tot}}$), with total length $M_{\mathrm{tot}} p_1^2 \le X + p_1^2 \le 2X$.

Inside each block $B_M$, let $m_0(M) \in [M p_1^2, M p_1^2 + p_1 p_2)$ be the smallest integer satisfying $p_1 p_2 \mid (m_0(M) + 1)$. Every $m \in B_M$ with $p_1 p_2 \mid (m+1)$ has the form
$$
m(t) = m_0(M) + t p_1 p_2, \qquad 0 \le t < T(M) \le \frac{p_1}{p_2} + 1,
$$
and satisfies $m_0(M) \bmod p_1^2 + t p_1 p_2 < p_1^2$. By `val_shift_p1_block_exact`, the divisibility condition is $tp_2\equiv -v_{p_1}(m_0(M)!)\pmod q$. Since $q<p_2$ and both are prime, $p_2$ is invertible modulo $q$, giving exactly one residue class. Also $T(M)\ge\lfloor p_1/p_2\rfloor\ge(\ln X)^{15}-1>(\ln X)^2\ge q$ for sufficiently large $X$, so that class occurs in $[0,T(M))$. The shifts satisfying the condition form the nonempty sub-progression
$$
t = t_0(M) + q s, \qquad 0 \le t_0(M) < q, \qquad 0 \le s < S(M) \le \frac{T(M)}{q} + 1 \le \frac{p_1}{q p_2} + 2.
$$
Set $S_0 \coloneqq \lfloor (\ln X)^6 \rfloor$, and partition $[0, S(M))$ into $U(M) \coloneqq \lfloor S(M)/S_0 \rfloor$ disjoint full chunks $C_{M, u} = \{u S_0 + s' : 0 \le s' < S_0\}$ ($0 \le u < U(M)$) plus at most one remainder chunk of length $< S_0$.

1. **Remainder chunks:** At most $S_0$ elements per block $B_M$, totaling across all $M < M_{\mathrm{tot}}$ at most
   $$
   M_{\mathrm{tot}} S_0 \le \left(\frac{X}{p_1^2} + 1\right)(\ln X)^6 \le \frac{X}{p_1 p_2} \cdot \frac{p_2}{p_1}(\ln X)^6 + (\ln X)^6 \le \frac{X}{p_1 p_2 (\ln X)^9} + (\ln X)^6.
   $$
2. **Carry-hit full chunks (zero-correlation CRT bound):** Let $m_{M, u} \coloneqq m_0(M) + (t_0(M) + q u S_0) p_1 p_2$ be the start of $C_{M, u}$, and $a_{M, u} \coloneqq \lfloor m_{M, u} / p_2 \rfloor$. Call $C_{M, u}$ **carry-hit** if $(a_{M, u} \bmod p_2^2) + S_0 q p_1 \ge p_2^2$, and **carry-free** otherwise.
   Set $\Delta \coloneqq S_0 q p_1 p_2$. Note that
   $$
   \frac{\Delta}{p_2^3} = \frac{S_0 q p_1}{p_2^2} \le (\ln X)^6 \cdot (\ln X)^2 \cdot (\ln X)^{-15} = (\ln X)^{-7} \ll \frac{1}{2},
   $$
   so $2 \Delta < p_2^3$. By `carry_hit_mod_cube_band`, **every** element $m'(s') = m_{M, u} + s' q p_1 p_2$ ($0 \le s' < S_0$) in **any** carry-hit chunk satisfies:
   - $m'(s') \in [0, M_{\mathrm{tot}} p_1^2) \subseteq [0, 2X)$,
   - $m'(s') \equiv -1 \pmod{p_1}$ and $m'(s') \equiv -1 \pmod{p_2}$, and
   - $m'(s') \bmod p_2^3 \in [0, \Delta) \cup [p_2^3 - \Delta, p_2^3)$.

   Because $\Delta = (S_0 q p_1) p_2$ is an exact multiple of $p_2$, the two intervals $[0, \Delta)$ and $[p_2^3 - \Delta, p_2^3)$ contain exactly $2 S_0 q p_1$ residues $\equiv -1 \pmod{p_2}$. Since $\gcd(p_1, p_2^3) = 1$, CRT yields $2 S_0 q p_1$ residue classes modulo $p_1 p_2^3$. Since all chunks $C_{M, u}$ are pairwise disjoint, the total number of elements across **all** carry-hit chunks (regardless of any dependence between $t_0(M)$, $u$, and $M$) is at most
   $$
   2 S_0 q p_1 \left(\frac{2X}{p_1 p_2^3} + 1\right) = \frac{X}{p_1 p_2} \cdot \frac{4 S_0 q p_1}{p_2^2} + 2 S_0 q p_1 \le \frac{4 X}{p_1 p_2 (\ln X)^7} + 2 S_0 q p_1.
   $$

---

### Step 4: Carry-Free Chunks via Exact Rational Rotation & Erdős–Turán Discrepancy

Fix any **carry-free** full chunk $C_{M, u}$, with start $m_{M, u}$, $c_0 \coloneqq a_{M, u} \bmod p_2$, and $r_0 \coloneqq (-v_{p_2}(m_{M, u}!)) \bmod q \in \{0, \dots, q - 1\}$. By `dvd_val_shift_p2_iff_mod_qp2` (which combines **Exact Identity 2** with modular floor-division equivalence), for every $0 \le s' < S_0$:
$$
q \mid v_{p_2}(m'(s')!) \iff r_0 p_2 \le (c_0 + q p_1 s') \bmod (q p_2) < (r_0 + 1) p_2 \iff \left\{\frac{c_0}{q p_2} + \frac{p_1}{p_2} s'\right\} \in \left[\frac{r_0}{q},\, \frac{r_0 + 1}{q}\right).
$$
Crucially, $q$ cancels from the slope $\gamma \coloneqq p_1 / p_2$. Let $\alpha \coloneqq c_0 / (q p_2)$ and $I \coloneqq [r_0 / q, (r_0 + 1)/q)$ of length $1/q$. Apply the Erdős–Turán inequality (Montgomery, *Ten Lectures*, Ch. 1, Cor. 1.1; explicit constant $2(1 + 1/\pi) < 3$) with cutoff $H \coloneqq 2 q \le 2(\ln X)^2$:
$$
\#\bigl\{0 \le s' < S_0 : \{\alpha + \gamma s'\} \in I\bigr\}
\le \frac{S_0}{q} + \frac{S_0}{2 q + 1} + 3 \sum_{k=1}^{2q} \frac{1}{k} \left|\sum_{s'=0}^{S_0 - 1} e(k(\alpha + \gamma s'))\right|.
$$
Since $(p_2, p_1)$ is **well-spaced**, for every $1 \le k \le 2q \le 2(\ln X)^2$ we have $\|k \gamma\| \ge (\ln X)^{-3.5} > 0$, so by geometric summation and $|\sin(\pi t)| \ge 2\|t\|$:
$$
\left|\sum_{s'=0}^{S_0 - 1} e(k(\alpha + \gamma s'))\right| \le \frac{1}{|\sin(\pi k \gamma)|} \le \frac{1}{2 \|k \gamma\|} \le \frac{(\ln X)^{3.5}}{2}.
$$
Therefore,
$$
\#\bigl\{0 \le s' < S_0 : q \mid v_{p_2}(m'(s')!)\bigr\}
\le \frac{3 S_0}{2 q} + \frac{3}{2} (\ln X)^{3.5} (1 + \ln(2 q)).
$$
Because $S_0 / q \ge \frac{1}{2} (\ln X)^4$ while $(\ln X)^{3.5} \ln\ln X = o((\ln X)^4)$, for all sufficiently large $X$ (absolute), **every** carry-free full chunk satisfies
$$
\#\bigl\{0 \le s' < S_0 : q \mid v_{p_2}(m'(s')!)\bigr\} \le \frac{2 S_0}{q}.
$$

---

### Step 5: Summing Over All Chunks, Primes $q \in (Q_0, (\ln X)^2]$, and Band Pairs

Across all $M < M_{\mathrm{tot}}$ and $u < U(M) \le \frac{p_1}{q p_2 S_0} + \frac{2}{S_0}$, the carry-free chunks contribute at most
$$
M_{\mathrm{tot}} \left(\frac{p_1}{q p_2 S_0} + \frac{2}{S_0}\right) \frac{2 S_0}{q}
\le \left(\frac{X}{p_1^2} + 1\right)\left(\frac{2 p_1}{q^2 p_2} + \frac{4}{q}\right)
\le \frac{2 X}{p_1 p_2 q^2} + \frac{4 X}{p_1 p_2 (\ln X)^{15}} + 3 p_1.
$$
Adding the remainder-chunk and carry-hit bounds from Step 3 yields, for every well-spaced $(p_2, p_1) \in I_j \times J_j$ and prime $q \in (Q_0, (\ln X)^2]$:
$$
N(X; p_2, p_1, q) \le \frac{2 X}{p_1 p_2 q^2} + \frac{6 X}{p_1 p_2 (\ln X)^7} + 3 S_0 q p_1.
$$
Summing over all primes $q \in (Q_0, (\ln X)^2]$ (using $\sum_{q > Q_0} q^{-2} \le 1/Q_0$ and at most $(\ln X)^2$ primes):
$$
\sum_{Q_0 < q \le (\ln X)^2} N(X; p_2, p_1, q) \le \frac{X}{p_1 p_2}\left(\frac{2}{Q_0} + \frac{6}{(\ln X)^5}\right) + 3 (\ln X)^{10} p_1.
$$
Finally, summing over all $j < K$ and all well-spaced pairs $(p_2, p_1) \in I_j \times J_j$ (using $\sum_{j<K} A_j B_j \le 0.03 K$, at most $K L_{K-1}^{2.9}$ pairs, and $p_1 \le L_{K-1}^{1.7}$, so the non-$X$ sum is at most $3 K (\ln X)^{10} L_{K-1}^{4.6} = o_K(X)$):
$$
\sum_{j=0}^{K-1} \sum_{(p_2, p_1) \notin \mathcal{W}_j^{\mathrm{bad}}} \sum_{Q_0 < q \le (\ln X)^2} N(X; p_2, p_1, q)
\le \left(\frac{0.06\, K}{Q_0} + \frac{0.18\, K}{(\ln X)^5}\right) X + o_K(X)
\le \varepsilon X + o_K(X),
$$
by our choice $Q_0 = \lceil 0.06 K / \varepsilon \rceil$.

---

### Step 6: Quantifier Closure (Small Primes $q \le Q_0$ and Huge Primes $q > (\ln X)^2$)

Suppose $1 \le m \le X$ satisfies $G(m) \neq 1$.
- If $m \in \mathcal{B}_1(X)$ (no band-pair divides $m+1$; this automatically includes all $m$ with $m+1$ prime, since then $m+1$ has no two prime divisors): contributes $\le \varepsilon X$ by Step 1.
- If $m \in \mathcal{B}_{\mathrm{ws}}(X)$ (some non-well-spaced pair divides $m+1$): contributes $o_K(X)$ by Step 2.
- Otherwise, $m+1$ is divisible by at least one well-spaced pair $(p_2, p_1) \in I_j \times J_j$. Since $p_1 < p_1 p_2 - 1 \le m$, we have $v_{p_1}(m!) \ge 1$ and $G(m) \ge 1$, so $G(m) \neq 1$ forces the existence of a prime $q \mid G(m)$ in one of three ranges:
  1. **$q \le Q_0$ (fixed small primes):** By **Corollary A.4** (also obtained in Paper 2 (v3.0.0) Theorem 2（用到其证明的 Step 2）), for each fixed prime $q$, $\#\{1 \le m \le X : q \mid G(m)\} = o_q(X)$. Summing over the finitely many primes $q \le Q_0$ contributes $o_\varepsilon(X)$.
  2. **$Q_0 < q \le (\ln X)^2$ (intermediate-to-large window):** Since $q \mid G(m)$ implies $q \mid v_{p_1}(m!)$ and $q \mid v_{p_2}(m!)$, Step 5 bounds the total count by $\varepsilon X + o_\varepsilon(X)$.
  3. **$q > (\ln X)^2$ (super-logarithmic tail):** Let $\mathcal{E}_z \coloneqq \{1 \le m \le X : \#\{p \le z \text{ prime} : p \mid (m + 1)\} \le 1\}$. By our choice of $z(\varepsilon)$, $\#\mathcal{E}_z \le \varepsilon X$ for all sufficiently large $X$. For every $m \in [1, X] \setminus \mathcal{E}_z$, choose two distinct primes $r_1 < r_2 \le z$ dividing $m + 1$. By Legendre's identity (`GVal_dvd_digit_sum_sub` in `GDensityReduction.lean`), $q \mid G(m)$ implies $q \mid (s_{r_2}(m) - s_{r_1}(m))$. Since $|s_{r_2}(m) - s_{r_1}(m)| \le z(\log_2 X + 1) < (\ln X)^2 < q$ for large $X$, this forces $s_{r_1}(m) = s_{r_2}(m)$. Summing **Lemma B.1** (proved self-containedly in **Appendix B** below, also matching Paper 2 (`v3.0.0`), Theorem 3(1) with $\psi(X) = \ln X$) over all $\binom{\pi(z)}{2}$ pairs $r_1 < r_2 \le z$ bounds this set by $O_z(X / \ln X) = o_\varepsilon(X)$.

Combining all cases gives
$$
\limsup_{X \to \infty} \frac{\#\{1 \le m \le X : G(m) \neq 1\}}{X} \le 3\varepsilon.
$$
Since $\varepsilon > 0$ was arbitrary, $\lim_{X \to \infty} \frac{1}{X}\#\{1 \le m \le X : G(m) = 1\} = 1$. $\blacksquare$

---

## 5. Computational Companion & Empirical Tests

Run `python3 -X utf8 experiments/verify_conjecture41_proof.py` to reproduce the [archived results](../experiments/conjecture41_audit.json). The script uses explicit checks that raise `RuntimeError` on failure in both standard and `-O` mode.
1. **Constant arithmetic consistency** (internal arithmetic check of stated constants/exponents only — *not* a proof check):
   - Outward-rounded 12-digit decimal enclosure $c_0 = \ln(1.2)\ln(17/15) \in [0.022819939076,\, 0.022819939077]$ (computed at 80-digit `mpmath.iv` precision), Chebyshev ratio $\le 57.29571387$ (conservative $< 82.64462810 < 100$); explicit Erdős–Turán constant $2(1 + 1/\pi) \le 2.63661978 < 3$.
2. **Direct numerical checks of the five Lean-formalized local identities** (including 12 triples with $q \mid (p_i - 1)$):
   - `6,099` Identity 1 checks, `595` unique-mod checks, `922` Identity 2 checks, `922` rational-rotation equivalence checks, `480` carry-hit band checks, `62` explicit Erdős–Turán chunk checks — 0 mismatches.
3. **Joint divisibility on eight finite samples.** For each prime triple the script counts hits over the first $40{,}000$ candidates with $p_1p_2\mid m+1$. The observed rates range from $0.9380$ to $1.0106$ times $1/q^2$, so all eight are below twice that benchmark. Every triple has $p_2<q^{25}$, whereas the simultaneous hypotheses $p_2\ge(\ln X)^{50}$ and $q\le(\ln X)^2$ in Steps 3–5 imply $p_2\ge q^{25}$. These are finite comparisons with the $1/q^2$ benchmark.
4. **Descriptive counts at $X=200{,}000$.** There are $141{,}374$ indices with $G(m)=1$ ($70.6870\%$). There are $112{,}523$ indices ($56.2615\%$) with two distinct largest prime factors $p_1>p_2$ of $m+1$ and cofactor $b=(m+1)/(p_1p_2)<p_2$. The analytic regions $\mathcal U_A(X;\delta)$ and $\mathcal U_B(X;\delta)$ of v4.1 impose additional size conditions on the primes.

---

## Appendix A: Self-Contained Proof of Fixed-Modulus Joint Equidistribution (`eq:fixed-q-cancel`, Including $q \mid (p - 1)$)

To make Step 6(1) completely self-contained for independent referees without referring to Paper 2 or external papers, we include the full proof that for every fixed prime $q$, $\#\{1 \le m \le X : q \mid G(m)\} = o_q(X)$, covering **both** regimes $q \nmid (p - 1)$ and $q \mid (p - 1)$.

Throughout Appendix A, we state Lemmas A.2–A.3 for positive integers $X \in \mathbb{N}_{\ge 1}$ summed over $0 \le n < X$; passing to an arbitrary real cutoff $X \ge 1$ or shifting between $[0, \lfloor X \rfloor - 1]$ and $[1, X]$ alters any bounded average by at most $O(1/X) \to 0$. Write $e(t) \coloneqq e^{2\pi i t}$. A function $u : \mathbb{N}_{\ge 0} \to \mathbb{T} = \{z \in \mathbb{C} : |z| = 1\}$ is **strongly $b$-multiplicative** ($b \ge 2$) if $u(0) = 1$ and $u(b m + a) = u(m) u(a)$ for all $m \ge 0$ and $0 \le a < b$. For $0 \le s < b$, define the no-carry and carry branch coefficients:
$$
\alpha_s \coloneqq \frac{1}{b}\sum_{a=0}^{b-1-s} u(a + s)\overline{u(a)},
\qquad
\beta_s \coloneqq \frac{1}{b}\sum_{a=b-s}^{b-1} u(a + s - b)\overline{u(a)}
$$
(with $\beta_0 = 0$). Trivially $|\alpha_s| + |\beta_s| \le \frac{b - s}{b} + \frac{s}{b} = 1$.

### Lemma A.1 (Unified Strongly $b$-Multiplicative Representation)
Let $p$ and $q$ be primes and $r \in \{1, \dots, q - 1\}$. There exist a prime-power base $b_p = p^{e_p}$, a real frequency $\alpha \in \mathbb{R}$, and a strongly $b_p$-multiplicative function $u : \mathbb{N}_{\ge 0} \to \mathbb{T}$ such that
$$
e\!\left(\frac{r\, v_p(m!)}{q}\right) = e(\alpha m)\, u(m) \qquad (\forall m \ge 0),
$$
and the $s = 1$ branch coefficients satisfy $|\alpha_1| + |\beta_1| \le 1 - \frac{4}{b_p q^2}$.

**Proof.** First, by `two_mul_abs_cos_le_two_sub_four_div_sq` (Lean 4, `AnalyticBridge.lean`), for every $r \in \{1, \dots, q - 1\}$:
$$
|1 + e(r/q)| = 2\left|\cos\!\left(\frac{\pi r}{q}\right)\right| \le 2\cos\!\left(\frac{\pi}{q}\right) = 2 - 4\sin^2\!\left(\frac{\pi}{2q}\right) \le 2 - \frac{4}{q^2}.
$$
- **Case (a): $q \nmid (p - 1)$.** Choose $r' \in \{1, \dots, q - 1\}$ with $(p - 1)r' \equiv r \pmod q$. By Legendre's identity $(p - 1) v_p(m!) = m - s_p(m)$, we have $e(r v_p(m!)/q) = e(r' m / q) u(m)$ where $u(m) = e(-r' s_p(m)/q)$ is strongly $p$-multiplicative and hence strongly $b_p$-multiplicative for $b_p = p^2 \ge 4$.
  Consider the two distinct indices $a_1 = 0$ and $a_2 = p - 1$ in $\{0, \dots, b_p - 2\}$ (even for $p = 2$, $b_2 = 4$ and $a_1 = 0, a_2 = 1$ satisfy $a_2 + 1 = 2 < 4$). Since $s_p(0) = 0, s_p(1) = 1, s_p(p - 1) = p - 1, s_p(p) = 1$, we have $u(1)\overline{u(0)} = e(-r'/q)$ and $u(p)\overline{u(p - 1)} = e(r'(p - 2)/q)$, whose ratio is $e(r'(p - 1)/q) = e(r/q)$. Pairing $a = 0$ and $a = p - 1$ in $\alpha_1$:
  $$
  |\alpha_1| \le \frac{(b_p - 3) + |1 + e(r/q)|}{b_p} \le 1 - \frac{1}{b_p} - \frac{4}{b_p q^2}.
  $$
  Since $|\beta_1| = \frac{1}{b_p}|u(0)\overline{u(b_p - 1)}| = \frac{1}{b_p}$, adding gives $|\alpha_1| + |\beta_1| \le 1 - \frac{4}{b_p q^2}$.

- **Case (b): $q \mid (p - 1)$.** Here $p \ge 3$ and $q \ge 2$, so $b_p \coloneqq p^q \ge 9$. By the exact base-$p$ weighted-digit congruence
  $$
  v_p(m!) \equiv \sum_{j \ge 0} j\, d_j^{(p)}(m) \pmod{p - 1}
  $$
  (formalized in Lean 4 as `padicValNat_factorial_mod_pred` in `GDensityReduction.lean`: writing $m = \sum_{j \ge 0} d_j p^j$, $v_p(m!) = \sum_{j \ge 1} d_j \frac{p^j - 1}{p - 1}$ and $\frac{p^j - 1}{p - 1} = \sum_{t=0}^{j-1} p^t \equiv j \pmod{p - 1}$), and since $q \mid (p - 1)$, we have $v_p(m!) \equiv w_{p,q}(m) \coloneqq \sum_{j \ge 0} (j \bmod q)\, d_j^{(p)}(m) \pmod q$.
  Set $\alpha = 0$ and $u(m) \coloneqq e(r\, w_{p,q}(m)/q)$. Writing $m = p^q m' + a$ ($0 \le a < p^q$) shifts every base-$p$ digit of $m'$ by $q$ positions, preserving $j \bmod q$, so $w_{p,q}(p^q m' + a) = w_{p,q}(m') + w_{p,q}(a)$ and $u$ is strongly $b_p$-multiplicative.
  Taking $a_1 = 0$ and $a_2 = p - 1$ in $\{0, \dots, b_p - 2\}$ (since $p < p^q$), we have $w_{p,q}(0) = w_{p,q}(1) = w_{p,q}(p - 1) = 0$ (all in position $j = 0$) while $w_{p,q}(p) = 1$ (in position $j = 1$, and $1 \bmod q = 1$). Thus $u(1)\overline{u(0)} = 1$ and $u(p)\overline{u(p - 1)} = e(r/q)$, so their ratio is again $e(r/q)$ and the identical pairing bound yields $|\alpha_1| + |\beta_1| \le 1 - \frac{4}{b_p q^2}$. $\blacksquare$

### Lemma A.2 ($L^2$ Correlation Contraction)
Let $u : \mathbb{N}_{\ge 0} \to \mathbb{T}$ be strongly $b$-multiplicative ($b \ge 2$).
1. For every integer $h \ge 0$ and $L \ge 1$ with $B \coloneqq b^L > h$, define the $B$-periodic truncation $g_{h,L}(n) \coloneqq u((n \bmod B) + h)\overline{u(n \bmod B)}$ if $(n \bmod B) < B - h$, and $0$ otherwise, with period mean $M(g_{h,L}) \coloneqq B^{-1}\sum_{t=0}^{B-1} g_{h,L}(t)$. Then for every $X \ge 1$, $u(n + h)\overline{u(n)}$ differs from $g_{h,L}(n)$ on at most $h\lfloor X/B\rfloor + h$ indices $n \in [0, X - 1]$. Consequently, $\gamma_u(h) \coloneqq \lim_{X \to \infty} X^{-1}\sum_{n=0}^{X-1} u(n+h)\overline{u(n)}$ exists, equals $\lim_{L \to \infty} M(g_{h,L})$, and obeys $|M(g_{h,L}) - \gamma_u(h)| \le h / b^L$.
2. For all $h' \ge 0$ and $0 \le s < b$, $\gamma_u(b h' + s) = \alpha_s \gamma_u(h') + \beta_s \gamma_u(h' + 1)$.
3. If $|\alpha_1| + |\beta_1| \le 1 - d$ for $d \in (0, 1]$, then for all $L \ge 1$,
   $$
   \frac{1}{b^L}\sum_{h=0}^{b^L - 1} |\gamma_u(h)| \le \exp\!\left(-\frac{d L}{2 b}\right).
   $$

**Proof.**
1. Write $n = B m + t$ ($0 \le t < B$). When $t < B - h$, strong $b$-multiplicativity gives $u(B m + t + h)\overline{u(B m + t)} = u(t + h)\overline{u(t)} = g_{h,L}(n)$, so discrepancies occur only for $B - h \le t < B$ (at most $h\lfloor X/B\rfloor + h$ positions in $[0, X - 1]$). Hence $\left|X^{-1}\sum_{n=0}^{X-1} u(n+h)\overline{u(n)} - M(g_{h,L})\right| \le \frac{h}{b^L} + \frac{h + 2b^L}{X}$. For $L_2 > L_1$ with $b^{L_1} > h$, writing $t_2 = b^{L_1} m + t_1$ shows $g_{h,L_2}(t_2) = g_{h,L_1}(t_1)$ whenever $t_1 < b^{L_1} - h$, so $|M(g_{h,L_2}) - M(g_{h,L_1})| \le h / b^{L_1}$. Thus $\{M(g_{h,L})\}_L$ is Cauchy with limit $\gamma_u(h)$ satisfying $|M(g_{h,L}) - \gamma_u(h)| \le h / b^L$, and letting $X \to \infty$ then $L \to \infty$ identifies $\gamma_u(h)$ with the Cesàro limit.
2. Splitting $n = b m + a$ ($0 \le a < b$) into no-carry ($a < b - s$) and carry ($a \ge b - s$) and letting the block count $M \to \infty$ yields $\gamma_u(b h' + s) = \alpha_s \gamma_u(h') + \beta_s \gamma_u(h' + 1)$.
3. Set $\lambda_s \coloneqq |\alpha_s| + |\beta_s| \in [0, 1]$. By convexity of $t \mapsto t^2$ (Jensen), $|\gamma_u(b h' + s)|^2 \le \lambda_s(|\alpha_s||\gamma_u(h')|^2 + |\beta_s||\gamma_u(h'+1)|^2)$. Summing over $0 \le h' < b^{L-1}$ and $0 \le s < b$, the endpoint difference is $|\gamma_u(b^{L-1})|^2 - |\gamma_u(0)|^2 \le 1 - 1 = 0$, so $S(L) \coloneqq b^{-L}\sum_{h=0}^{b^L-1} |\gamma_u(h)|^2$ obeys $S(0) = |\gamma_u(0)|^2 = 1$ and $S(L) \le \theta_u S(L - 1)$ with $\theta_u = b^{-1}\sum_{s=0}^{b-1} \lambda_s^2 \le \frac{(b - 1) + (1 - d)^2}{b} \le 1 - \frac{d}{b}$ (where $0 < d \le 1 < b$). By `jensen_contraction_iter` (Lean 4, `AnalyticBridge.lean`), $S(L) \le \exp(-d L / b)$, and Cauchy–Schwarz gives $b^{-L}\sum_{h=0}^{b^L-1} |\gamma_u(h)| \le \sqrt{S(L)} \le \exp(-d L / (2 b))$. $\blacksquare$

### Lemma A.3 (Fixed-$q$ Coprime-Base Joint Cancellation — `eq:fixed-q-cancel`)
Let $k \ge 1$, let $p_1, \dots, p_k$ be distinct primes, let $q$ be a prime, let $(r_1, \dots, r_k) \in (\mathbb{Z}/q\mathbb{Z})^k \setminus \{\mathbf{0}\}$, and let $\alpha_0 \in \mathbb{R}$. Then
$$
\lim_{X \to \infty} \frac{1}{X}\sum_{m=0}^{X-1} e(\alpha_0 m)\, e\!\left(\frac{1}{q}\sum_{i=1}^k r_i v_{p_i}(m!)\right) = 0.
$$

**Proof.** Apply Lemma A.1 to each active index $i$ with $r_i \neq 0$, absorbing all linear phases into $e(\alpha m)$, to rewrite the summand as $F(m) = e(\alpha m)\prod_{i \in A} u_i(m)$ where $A \neq \emptyset$ and the bases $b_i = p_i^{e_i}$ ($i \in A$) are pairwise coprime. Pick any $i_0 \in A$; by Lemma A.1, $u_{i_0}$ has $d \coloneqq 4/(b_{i_0} q^2) > 0$.

For any fixed $h \ge 0$ and depths $L_i$ with $B_i \coloneqq b_i^{L_i} > h$, since $\{B_i\}_{i \in A}$ are pairwise coprime, CRT implies that the $\bigl(\prod_{i \in A} B_i\bigr)$-periodic function $G_h(n) \coloneqq \prod_{i \in A} g_{i,h,L_i}(n)$ has period mean $M(G_h) = \prod_{i \in A} M(g_{i,h,L_i})$. Restoring the $h$ tail terms $X - h \le n < X$ (error $\le h/X$), telescoping $F(n+h)\overline{F(n)} - e(\alpha h) G_h(n)$ via Lemma A.2(1) (error $\le \sum_{i \in A}(h/B_i + h/X)$), and accounting for the incomplete final period of $G_h$ (error $\le 2(\prod_{i \in A} B_i)/X$) gives, upon letting $X \to \infty$ first (for fixed $h$ and $\{L_i\}$):
$$
\limsup_{X \to \infty} \left|C_X(h) - e(\alpha h)\prod_{i \in A} M(g_{i,h,L_i})\right| \le \sum_{i \in A} \frac{h}{b_i^{L_i}},
\qquad
C_X(h) \coloneqq \frac{1}{X}\sum_{n=0}^{X-1-h} F(n+h)\overline{F(n)}.
$$
Letting all $L_i \to \infty$ establishes $\gamma_F(h) \coloneqq \lim_{X \to \infty} C_X(h) = e(\alpha h)\prod_{i \in A} \gamma_{u_i}(h)$ and hence $|\gamma_F(h)| \le |\gamma_{u_{i_0}}(h)|$.

Finally, extending $F$ by $0$ outside $\{0, \dots, X - 1\}$, the van der Corput inequality for any integer $H \ge 1$ gives
$$
\left|\frac{1}{X}\sum_{n=0}^{X-1} F(n)\right|^2 \le \left(1 + \frac{H}{X}\right)\left(\frac{1}{H} + \frac{2}{H}\sum_{h=1}^{H-1} |C_X(h)|\right).
$$
Fix $H = b_{i_0}^L$ and let $X \to \infty$ first, then apply Lemma A.2(3):
$$
\limsup_{X \to \infty} \left|\frac{1}{X}\sum_{n=0}^{X-1} F(n)\right|^2 \le \frac{1}{b_{i_0}^L} + \frac{2}{b_{i_0}^L}\sum_{h=1}^{b_{i_0}^L - 1} |\gamma_{u_{i_0}}(h)| \le \frac{1}{b_{i_0}^L} + 2\exp\!\left(-\frac{d L}{2 b_{i_0}}\right).
$$
Letting $L \to \infty$ yields $\lim_{X \to \infty} \frac{1}{X}\sum_{n=0}^{X-1} F(n) = 0$. $\blacksquare$

### Corollary A.4 (Density Zero of $\{m : q \mid G(m)\}$ for Each Fixed Prime $q$)
For every fixed prime $q$, $\lim_{X \to \infty} \frac{1}{X}\#\{1 \le m \le X : q \mid G(m)\} = 0$.

The fixed-modulus joint distribution on arithmetic progressions used here is available in Berend–Kolesnik, [*Regularity of patterns in the factorization of* $n!$](https://cris.bgu.ac.il/en/publications/regularity-of-patterns-in-the-factorization-of-n-2/), Theorem 2.4. The proof below obtains the same distribution input from Lemma A.3.

**Proof.** Fix any $z \ge 3$, let $\mathcal{P}_z$ be the primes $\le z$, and let $P(z) \coloneqq \prod_{p \in \mathcal{P}_z} p$. Partition $[1, X]$ into $\mathcal{E}_z \coloneqq \{m : \#\{p \in \mathcal{P}_z : p \mid (m+1)\} \le 1\}$ and the disjoint sets $\mathcal{A}_T(X) \coloneqq \{1 \le m \le X : \{p \in \mathcal{P}_z : p \mid (m+1)\} = T\}$ over all $T \subseteq \mathcal{P}_z$ with $|T| \ge 2$. Each $\mathcal{A}_T$ is a union of arithmetic progressions modulo $P(z)$ of natural density $\delta_T = \prod_{p \in T} p^{-1} \prod_{p \in \mathcal{P}_z \setminus T}(1 - p^{-1})$.

On each residue class $m \equiv a \pmod{P(z)}$, detect $m \equiv a \pmod{P(z)}$ by $\frac{1}{P(z)}\sum_{c \bmod P(z)} e(c(m - a)/P(z))$ and detect $\forall p \in T,\; q \mid v_p(m!)$ by $q^{-|T|}\sum_{\mathbf{r} \in (\mathbb{Z}/q\mathbb{Z})^T} e\bigl(\frac{1}{q}\sum_{p \in T} r_p v_p(m!)\bigr)$. The $\mathbf{r} = \mathbf{0}$ term gives $\delta_T q^{-|T|} X + O_z(1)$, while every $\mathbf{r} \neq \mathbf{0}$ term is $o_{z, q}(X)$ by Lemma A.3 (with $\alpha_0 = c / P(z)$). Summing over all $T \subseteq \mathcal{P}_z$ with $|T| \ge 2$ and adding $\mathcal{E}_z$:
$$
\limsup_{X \to \infty} \frac{\#\{1 \le m \le X : q \mid G(m)\}}{X}
\le \delta(\mathcal{E}_z) + \sum_{T \subseteq \mathcal{P}_z} \delta_T q^{-|T|}
= \left(1 + \sum_{p \le z}\frac{1}{p - 1}\right)\prod_{p \le z}\left(1 - \frac{1}{p}\right) + \prod_{p \le z}\left(1 - \frac{1 - 1/q}{p}\right).
$$
Since $1 - 1/q \ge 1/2$, both terms are $O((\ln z)^{-1/2}) \to 0$ as $z \to \infty$. Letting $z \to \infty$ completes the proof. $\blacksquare$

---

## Appendix B: Self-Contained Proof of the Base-Digit-Sum Equality Bound (Step 6(3))

To eliminate the final external dependency in Step 6(3), we include the short self-contained proof that two distinct fixed prime bases rarely share the same digit sum.

### Lemma B.1 (Density Zero for Equal Digit Sums in Two Distinct Prime Bases)
For any two fixed distinct primes $p < r$,
$$
\#\bigl\{1 \le m \le X : s_p(m) = s_r(m)\bigr\} = O_{p, r}\!\left(\frac{X}{\ln X}\right)
\qquad (X \to \infty),
$$
where $s_p(m)$ denotes the sum of base-$p$ digits of $m$.

**Proof.** For $X \ge \max(p, r)$, set $\ell_p \coloneqq \lfloor \log_p X \rfloor + 1$, so that $X < p^{\ell_p} \le p X$. When $m$ is sampled uniformly from the complete block $\{0, 1, \dots, p^{\ell_p} - 1\}$, its $\ell_p$ base-$p$ digits are i.i.d. uniform on $\{0, 1, \dots, p - 1\}$, each with mean $\frac{p - 1}{2}$ and variance $\frac{p^2 - 1}{12}$. Setting $c_p \coloneqq \frac{p - 1}{2 \ln p}$, we obtain
$$
\mathbb{E}_{p^{\ell_p}}[s_p] = \frac{p - 1}{2}\,\ell_p = c_p \ln X + O_p(1),
\qquad
\operatorname{Var}_{p^{\ell_p}}(s_p) = \frac{p^2 - 1}{12}\,\ell_p = O_p(\ln X).
$$
For any fixed $\eta > 0$ and all sufficiently large $X$ (so that the $O_p(1)$ term has magnitude $\le \frac{\eta}{2}\ln X$), Chebyshev's inequality on $\{0, \dots, p^{\ell_p} - 1\}$ yields
$$
\#\bigl\{1 \le m \le X : |s_p(m) - c_p \ln X| \ge \eta \ln X\bigr\}
\le \#\bigl\{0 \le m < p^{\ell_p} : |s_p(m) - \mathbb{E}_{p^{\ell_p}}[s_p]| \ge \tfrac{\eta}{2}\ln X\bigr\}
\le p^{\ell_p} \cdot \frac{O_p(\ln X)}{(\tfrac{\eta}{2}\ln X)^2}
= O_{p, \eta}\!\left(\frac{X}{\ln X}\right),
$$
and the identical estimate holds for base $r$.

Now consider $f(t) \coloneqq \frac{t - 1}{\ln t}$ on $t > 1$. Its derivative is $f'(t) = \frac{\ln t - (1 - 1/t)}{(\ln t)^2} > 0$ for all $t > 1$ (since $g(t) \coloneqq \ln t - 1 + 1/t$ satisfies $g(1) = 0$ and $g'(t) = (t - 1)/t^2 > 0$). Thus $p < r \implies c_p < c_r$. Setting $\eta \coloneqq (c_r - c_p)/3 > 0$, any $m \in [1, X]$ outside both deviation sets satisfies
$$
s_r(m) - s_p(m) > (c_r - c_p - 2\eta)\ln X = \frac{c_r - c_p}{3}\ln X > 0,
$$
and hence $s_p(m) \neq s_r(m)$. Consequently $\{1 \le m \le X : s_p(m) = s_r(m)\}$ is contained in the union of the two deviation sets, giving $\#\{1 \le m \le X : s_p(m) = s_r(m)\} = O_{p, r}(X / \ln X)$. $\blacksquare$
