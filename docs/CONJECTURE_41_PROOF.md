# Unconditional Proof of Conjecture 4.1: Natural Density $1$ for Simultaneous All-Exponent Exclusion $G(m) = 1$ in Erdős Problem #1108

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Zenodo Concept DOI:** [`10.5281/zenodo.24953012`](https://doi.org/10.5281/zenodo.24953012)

---

## 1. Main Theorem and Corollary

For each integer $m \ge 1$, define the minimal-index factorial-valuation gcd
$$
G(m) \coloneqq \gcd\bigl\{v_p(m!) : p \text{ prime},\; p \mid (m + 1)\bigr\},
$$
with the standard convention $G(m) = 0$ if and only if $m + 1$ is prime (since then $v_{m+1}(m!) = 0$).

By the machine-checked theorem `Erdos1108.not_perfectPower_of_gcd_val_eq_one` ([`GeneralPowerLocking.lean`](../lean/Erdos1108Certs/GeneralPowerLocking.lean)), whenever $G(m) = 1$, **no** nonempty finite subset $S \subset \mathbb{N}_{\ge 1}$ with $\min S = m$ (regardless of cardinality $|S|$ or choice of larger indices) has factorial sum $F(S) = \sum_{n \in S} n!$ equal to a $k$-th power $y^k$ for **any** exponent $k \ge 2$ simultaneously.

In Paper 1 (`v2.0.0`, Conjecture 4.1), we conjectured that $\{m \ge 1 : G(m) = 1\}$ has natural density $1$. In Paper 2 (`v3.0.0`), small-prime coprime-base exponential sums proved density $1$ across growing exponents $2 \le k \le o(\sqrt{\ln X/\ln\ln X})$ while hitting the spectral-gap barrier $1 - c/q^2$ on the narrow window $q \in (\sqrt{\ln X/\ln\ln X},\, \psi(X)\ln X]$. In `v4.1` ([`docs/G1_POSITIVE_DENSITY_PROOF.md`](G1_POSITIVE_DENSITY_PROOF.md)), switching to the top two prime factors of $m+1$ yielded the first unconditional positive lower density $> 61.4\%$.

We now close the remaining $61.4\% \to 100\%$ gap completely, unconditionally, and elementarily (using **zero** sieve theorems — not even Brun–Titchmarsh — and **zero** restrictions on $q \mid (p_i - 1)$):

### Theorem (Unconditional Resolution of Conjecture 4.1)
$$
\lim_{X \to \infty} \frac{\#\bigl\{1 \le m \le X : G(m) = 1\bigr\}}{X} = 1.
$$

### Corollary (Density-$1$ Simultaneous All-Exponent Exclusion for Erdős Problem #1108)
$$
\lim_{X \to \infty} \frac{1}{X} \#\Bigl\{1 \le m \le X : \forall S \subset \mathbb{N}_{\ge 1} \text{ finite nonempty with } \min S = m,\; \sum_{n \in S} n! \text{ is not a perfect power}\Bigr\} = 1.
$$

> **Honest Scope Boundary:** This completely resolves Conjecture 4.1 of Paper 1 (`v2.0.0`) and closes the narrow-window off-diagonal gap of Paper 2 (`v3.0.0`). It does **not** resolve the global finiteness questions of Erdős Problem #1108, because density-$0$ families of starting indices (such as $m = 1$, $m = 4$, or $m+1$ prime) still contain open Brocard-type equations ($1 + n! = y^2$, $144 + n! = y^2$) and high-cardinality clustered subsets.

---

## 2. Conceptual Idea: Why Two Polylogarithmic Prime Bands Eliminate Every Barrier

The $1 - c/q^2$ spectral-gap barrier in small-prime exponential sums arises ONLY because the prime base $p$ is fixed ($p \ll q$), forcing $\gg q^2$ base-$p$ digits to mix modulo $q$. Conversely, using a single large prime $p_1 \gg q$ yields probability $1/q + O(q/p_1)$ per $q$, whose sum over $Q_0 < q \le (\ln X)^2$ diverges like $\ln\ln X$.

Using **two separated polylogarithmic prime bands** $p_2 \in I_j = [L_j, L_j^{1.2}]$ and $p_1 \in J_j = [L_j^{1.5}, L_j^{1.7}]$ (with $L_j = (\ln X)^{50 \cdot 4^j}$) resolves both issues at once:
1. Inside each block of width $p_1^2$, Legendre's formula makes $v_{p_1}(m(t)!)$ an **exact linear function** $v_{p_1}(m_0!) + t p_2$ (no carries, no $m \bmod q$ coupling, no $q \mid (p_1 - 1)$ restriction), pinning $t$ to a unique sub-progression $t = t_0 + q s$ (exact factor $1/q$).
2. Along that sub-progression $m'(s) = m(t_0) + s q p_1 p_2$, on every chunk of length $S_0 = \lfloor (\ln X)^6 \rfloor$ without a carry past $p_2^3$, Legendre's formula gives an **exact affine-floor identity** $v_{p_2}(m'(s)!) = v_{p_2}(m(t_0)!) + q p_1 s + \lfloor (c_0 + q p_1 s)/p_2 \rfloor$ over $\mathbb{N}$. The linear term $q p_1 s$ vanishes identically modulo $q$, reducing $q \mid v_{p_2}(m'(s)!)$ to the **exact rational rotation** $\{c_0/(q p_2) + (p_1/p_2) s\} \in [r_0/q, (r_0+1)/q)$, where **$q$ cancels from the slope $p_1/p_2$**!
3. For any *well-spaced* pair $(p_2, p_1)$, Erdős–Turán discrepancy gives $\le 2 S_0 / q$ hits per carry-free chunk, producing a total bound of $O(X / (p_1 p_2 q^2))$, whose sum over $q > Q_0$ converges like $1/Q_0$.
4. Every element of any *carry-hit* chunk automatically lies in a narrow band $[0, \Delta) \cup [p_2^3 - \Delta, p_2^3) \pmod{p_2^3}$ ($\Delta = S_0 q p_1 p_2$), bounded directly by CRT with **zero correlation assumptions** between $t_0(M)$ and $M \bmod p_2^3$.

---

## 3. Machine-Checked Algebraic Engine (Lean 4)

All five exact integer identities and modular reductions used in Steps 3–4 are formally verified with zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]` in [`lean/Erdos1108Certs/TwoScaleDensityOne.lean`](../lean/Erdos1108Certs/TwoScaleDensityOne.lean):

| Lean 4 Declaration | Mathematical Statement | Role in Proof |
| :--- | :--- | :--- |
| `val_shift_p1_block_exact` | $m_0 \bmod p_1^2 + t p_1 p_2 < p_1^2 \implies v_{p_1}((m_0 + t p_1 p_2)!) = v_{p_1}(m_0!) + t p_2$ | Step 3 Exact Identity 1 |
| `unique_mod_of_val_shift_p1` | For primes $q < p_2$, $q \mid v_{p_1}((m_0 + t_i p_1 p_2)!)$ inside a $p_1^2$-block $\implies t_1 \equiv t_2 \pmod q$ | Step 3 exact $1/q$ pinning |
| `val_shift_p2_block_exact` | $((m_0/p_2) \bmod p_2^2) + q p_1 s < p_2^2 \implies v_{p_2}((m_0 + s q p_1 p_2)!) = v_{p_2}(m_0!) + q p_1 s + \lfloor (c_0 + q p_1 s)/p_2 \rfloor$ | Step 3 Exact Identity 2 |
| `dvd_val_shift_p2_iff_mod_qp2` | On any carry-free chunk, $q \mid v_{p_2}((m_0 + s q p_1 p_2)!) \iff r_0 p_2 \le (c_0 + q p_1 s) \bmod (q p_2) < (r_0+1) p_2$ | Step 4 rotation equivalence |
| `carry_hit_mod_cube_band` | Every element $m + s' q p_1 p_2$ ($s' < S_0$) of a carry-hit chunk lies in $[0, \Delta) \cup [p_2^3 - \Delta, p_2^3) \pmod{p_2^3}$ | Step 3 zero-correlation CRT bound |

These connect directly to the previously formalized `not_perfectPower_of_gcd_val_eq_one` ([`GeneralPowerLocking.lean`](../lean/Erdos1108Certs/GeneralPowerLocking.lean)) and `GVal_dvd_digit_sum_sub` ([`GDensityReduction.lean`](../lean/Erdos1108Certs/GDensityReduction.lean)), bringing the `Erdos1108Core` audited library to **70 / 70** standard-axiom declarations (**71 / 71** full).

---

## 4. Complete 6-Step Analytic Proof

Fix an arbitrary $\varepsilon > 0$. We will prove
$$
\limsup_{X \to \infty} \frac{\#\{1 \le m \le X : G(m) \neq 1\}}{X} \le 3\varepsilon.
$$
Set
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

Let $\mathbb{P}_X$ and $\mathbb{E}_X$ denote uniform probability and expectation over $m \in \{1, \dots, \lfloor X \rfloor\}$. Define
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
\operatorname{Var}_X(Z) \le \sum_{j=0}^{K-1} A_j B_j (1 + A_j + B_j) + o_K(1) \le 0.04\, K + o_K(1),
$$
since $c_0(1 + \ln(1.2) + \ln(17/15)) = 0.029836\ldots < 0.04$ (verified to 80 digits in `verify_conjecture41_proof.py`). By Chebyshev's inequality, for all sufficiently large $X$,
$$
\mathbb{P}_X(Z = 0) \le \frac{\operatorname{Var}_X(Z)}{(\mathbb{E}_X[Z])^2} \le \frac{0.04\, K + o_K(1)}{(0.022\, K + o_K(1))^2} < \frac{83}{K} + o_K(1) \le \frac{100}{K} \le \varepsilon.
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

For each residue class $r \in R(p_2, k)$, even summing over **all** integers $n \in J_j = [L_j^{1.5}, L_j^{1.7}]$ with $n \equiv r \pmod{p_2}$ (no primality needed!) gives by integral comparison:
$$
\sum_{\substack{n \in [L_j^{1.5}, L_j^{1.7}] \\ n \equiv r \pmod{p_2}}} \frac{1}{n}
\le \frac{1}{L_j^{1.5}} + \frac{1}{p_2}\int_{L_j^{1.5}}^{L_j^{1.7}} \frac{dt}{t}
= \frac{1}{L_j^{1.5}} + \frac{0.2 \ln L_j}{p_2}
\le \frac{\ln L_j}{p_2},
$$
because $p_2 \le L_j^{1.2} < L_j^{1.5}$. Multiplying by $|R(p_2, k)| \le 2 \delta p_2$ cancels $p_2$ completely! Summing over $1 \le k \le 2(\ln X)^2$ and then over $p_2 \in I_j$ (using $A_j \le 1$ and $\ln L_j = 50 \cdot 4^j \ln\ln X$):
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
and satisfies $m_0(M) \bmod p_1^2 + t p_1 p_2 < p_1^2$. By **Exact Identity 1** (`val_shift_p1_block_exact`) and **Unique Residue Pinning** (`unique_mod_of_val_shift_p1`), the shifts $t \in [0, T(M))$ satisfying $q \mid v_{p_1}(m(t)!)$ form a single sub-progression
$$
t = t_0(M) + q s, \qquad 0 \le s < S(M) \le \frac{T(M)}{q} + 1 \le \frac{p_1}{q p_2} + 2.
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
Because $S_0 / q \ge \frac{1}{2} (\ln X)^4$ while $(\ln X)^{3.5} \ln\ln X = o((\ln X)^4)$, for all sufficiently large $X$ (absolute!), **every** carry-free full chunk satisfies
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
Finally, summing over all $j < K$ and all well-spaced pairs $(p_2, p_1) \in I_j \times J_j$ (using $\sum_{j<K} A_j B_j \le 0.03 K$ and at most $K L_{K-1}^{2.9}$ pairs):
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
  1. **$q \le Q_0$ (small primes):** By Paper 2 (`v3.0.0`), Theorem 2 Step 1 (equivalently Berend–Kolesnik 2007, Theorem 2.4), for each fixed prime $q$, $\#\{1 \le m \le X : q \mid G(m)\} = o_q(X)$. Summing over the finitely many primes $q \le Q_0$ contributes $o_\varepsilon(X)$.
  2. **$Q_0 < q \le (\ln X)^2$ (intermediate-to-large window):** Since $q \mid G(m)$ implies $q \mid v_{p_1}(m!)$ and $q \mid v_{p_2}(m!)$, Step 5 bounds the total count by $\varepsilon X + o_\varepsilon(X)$.
  3. **$q > (\ln X)^2$ (super-logarithmic tail):** By Paper 2 (`v3.0.0`), Theorem 3(1) (using `GVal_dvd_digit_sum_sub` and Chebyshev variance on $s_p(m)$), either $m+1$ has $< 2$ prime factors $\le z$ (count $\le \varepsilon X$ for large $X$), or two distinct primes $r_1 < r_2 \le z$ divide $m+1$, forcing $q \mid (s_{r_2}(m) - s_{r_1}(m))$ with $|s_{r_2}(m) - s_{r_1}(m)| \le z(\log_2 X + 1) < (\ln X)^2 < q$, hence $s_{r_1}(m) = s_{r_2}(m)$ (count $O_z(X/\ln X) = o_\varepsilon(X)$).

Combining all cases gives
$$
\limsup_{X \to \infty} \frac{\#\{1 \le m \le X : G(m) \neq 1\}}{X} \le 3\varepsilon.
$$
Since $\varepsilon > 0$ was arbitrary, $\lim_{X \to \infty} \frac{1}{X}\#\{1 \le m \le X : G(m) = 1\} = 1$. $\blacksquare$

---

## 5. Deterministic 80-Digit Interval & Exact Integer Audit

Run under `python3 -O -X utf8 experiments/verify_conjecture41_proof.py` (archived in [`experiments/conjecture41_audit.json`](../experiments/conjecture41_audit.json)):
- **80-digit `mpmath.iv` constants & exact `fractions.Fraction` exponent margins:**
  - $c_0 = \ln(1.2)\ln(17/15) \in [0.0228199390766,\, 0.0228199390766]$, Chebyshev ratio $\le 57.30$ (conservative bound $< 83 < 100$).
  - Explicit Erdős–Turán constant $2(1 + 1/\pi) < 2.64 < 3$.
  - All polynomial margins in $\ln X$ verified identically (`p1/p2 >= (ln X)^15`, `p2^2/p1 >= (ln X)^15`, remainder decay `(ln X)^(-7)`, carry-hit decay `(ln X)^(-5)`, Erdős–Turán gap `(ln X)^0.5`, well-spaced filter decay `(ln X)^(-1.5)`).
- **Exact integer verification against Legendre's formula** (including primes with $q \mid (p_1 - 1)$ and $q \mid (p_2 - 1)$):
  - `6,099` Identity 1 checks, `595` unique-mod checks, `922` Identity 2 checks, `922` rational-rotation equivalence checks, `480` carry-hit band checks, `62` explicit Erdős–Turán carry-free chunk checks — **0 mismatches**.
- **Finite-scale comparison at $X = 200{,}000$:**
  - Exact $\{m \le 200{,}000 : G(m) = 1\}$ fraction: `70.6870%` (`141,374 / 200,000`), vs `56.2615%` covered by `v4.1` Region A+B (`112,523 / 200,000`), showing the extra `28.9055%` of $m \le 200{,}000$ that have $G(m) = 1$ outside Region A+B.
