# Unconditional Positive Lower Density ($> 61.4\%$) for Simultaneous All-Exponent Exclusion $G(m) = 1$ in Erdős Problem #1108

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Zenodo Concept DOI:** [`10.5281/zenodo.24953012`](https://doi.org/10.5281/zenodo.24953012)

---

## 1. Main Theorem

For each integer $m \ge 1$, define the minimal-index valuation gcd
$$
G(m) := \gcd_{p \mid (m+1)} v_p(m!).
$$
By `Erdos1108.not_perfectPower_of_gcd_val_eq_one` (machine-checked in `lean/Erdos1108Certs/GeneralPowerLocking.lean`), whenever $G(m) = 1$, **no** nonempty finite subset $S \subset \mathbb{N}_{\ge 1}$ with $\min S = m$ (of arbitrary cardinality $|S|$ and arbitrary suffix) can yield a $k$-th power $F(S) = \sum_{n \in S} n! = y^k$ for **any** exponent $k \ge 2$ simultaneously.

In Paper 1 (`v2.0.0`) we proved positive density for each *fixed* exponent $k$, and in Paper 2 (`v3.0.0`) we proved density $1$ for growing exponents $k \le o(\sqrt{\ln X/\ln\ln X})$ while leaving even $\underline{\operatorname{dens}}\{m : G(m) = 1\} > 0$ open due to the narrow-window barrier $q \in (\sqrt{\ln X/\ln\ln X}, \psi(X)\ln X]$ inherent in small-prime exponential-sum methods (spectral gap $1 - c/q^2$).

Switching from fixed small primes to **the two largest prime factors $(p_1, p_2)$ of $m + 1$ coupled with the Brun–Titchmarsh inequality** bypasses the $1 - c/q^2$ exponential-sum barrier completely (reaching all primes $q \le X^{\delta/4}$) and yields the first unconditional positive lower density for $\{m : G(m) = 1\}$:

**Theorem (Unconditional $> 61.4\%$ All-Exponent Exclusion).**
$$
\underline{\operatorname{dens}}\bigl\{m \in \mathbb{N}_{\ge 1} : G(m) = 1\bigr\}
\;\ge\;
(\ln 2)^2 + \int_{1/3}^{1/2} \frac{1}{\alpha}\ln\!\left(\frac{2\alpha}{1-\alpha}\right) d\alpha
\;=\; 0.61427933\ldots \;>\; 61.4\%.
$$
In particular, the simpler Region A sub-argument alone gives $\underline{\operatorname{dens}}\{m : G(m) = 1\} \ge (\ln 2)^2 = 0.480453\ldots$ with zero degenerate $q \mid b$ cases.

---

## 2. Exact Algebraic Structure (Machine-Checked in Lean 4)

Formalized in [`lean/Erdos1108Certs/TwoLargePrimeDensity.lean`](../lean/Erdos1108Certs/TwoLargePrimeDensity.lean) (zero `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Uniqueness (`two_large_prime_unique`):** Whenever $m + 1 = b \cdot p_1 \cdot p_2$ with primes $p_2 < p_1$ and $1 \le b < p_2$, the triple $(b, p_1, p_2)$ is **uniquely determined** by $m$, with $p_1 = P_1(m+1)$, $p_2 = P_2(m+1)$, and $p_1^2, p_2^2 \nmid (m+1)$.
2. **Exact top-prime valuation (`val_large_prime_regionA`, `val_large_prime_regionB`):**
   - **Region A ($b p_2 < p_1$, i.e. $p_1 > \sqrt{m+1}$):** $v_{p_1}(m!) = b p_2 - 1$.
   - **Region B ($b p_2 < p_1^2$, automatic from $b < p_2 < p_1$):** $v_{p_1}(m!) = (b p_2 - 1) + u$, where $u := \lfloor (b p_2 - 1)/p_1 \rfloor < p_1$.
3. **Exact piecewise-linear second-prime valuation (`val_second_prime_exact`):**
   $$
   v_{p_2}(m!) = (b p_1 - 1) + S(p_2, k), \qquad k := \left\lfloor \frac{b p_1 - 1}{p_2} \right\rfloor, \qquad S(p, k) := \sum_{j \ge 0} \left\lfloor \frac{k}{p^j} \right\rfloor.
   $$
4. **Region A coprimality (`regionA_coprime_of_dvd_val`):** On Region A, any prime $q \mid v_{p_1}(m!) = b p_2 - 1$ automatically satisfies $\gcd(b, q) = \gcd(p_2, q) = 1$.

*(All formulas are also cross-checked directly against Legendre's formula on all $90{,}984$ Region A and $21{,}539$ Region B integers up to $X = 200{,}000$ in [`experiments/verify_g1_positive_density.py`](../experiments/verify_g1_positive_density.py) with 0 mismatches.)*

---

## 3. Complete Analytic Proof

Fix a small $\delta \in (0, 1/20)$ and a large cutoff $Q_0 \ge 2$. Define:
- **Region A** $\mathcal{U}_A(X; \delta)$: $m \le X$ with $m+1 = b p_1 p_2$, $p_1 \in (X^{1/2 + \delta}, X^{1 - 3\delta}]$, $p_1 p_2^2 \ge X^{1 + \delta}$.
- **Region B** $\mathcal{U}_B(X; \delta)$: $m \le X$ with $m+1 = b p_1 p_2$, $p_1 \in (X^{1/3 + \delta}, X^{1/2}]$, $p_2 \le p_1 X^{-\delta}$, $p_1 p_2^2 \ge X^{1 + \delta}$.

On both regions, $b p_1 p_2 \le X + 1$ and $p_1 p_2^2 \ge X^{1 + \delta}$ automatically force:
$$
L := \frac{p_2}{b} = \frac{p_1 p_2^2}{b p_1 p_2} \;\ge\; \frac{X^{1+\delta}}{X + 1} \;\ge\; \frac{1}{2} X^{\delta},
$$
so $b < p_2 < p_1$ for all large $X$, and the representation $(b, p_1, p_2)$ is a bijection onto $\mathcal{U}_A(X; \delta) \sqcup \mathcal{U}_B(X; \delta)$.

### Step 1: Asymptotic Densities of $\mathcal{U}_A$ and $\mathcal{U}_B$
Writing $p_1 = X^{\alpha_1}$, $p_2 = X^{\alpha_2}$ and summing $\lfloor (X+1)/(p_1 p_2) \rfloor = \frac{X}{p_1 p_2} + O(1)$ via Mertens' theorem (floor error $\sum_{p_1 \le X^{1-3\delta}} \pi(X/p_1) \ll_\delta X / \ln X = o(X)$):
$$
\lim_{\delta \to 0^+} \lim_{X \to \infty} \frac{\#\mathcal{U}_A(X; \delta)}{X} = \int_{1/2}^{1} \frac{d\alpha_1}{\alpha_1} \int_{(1-\alpha_1)/2}^{1-\alpha_1} \frac{d\alpha_2}{\alpha_2} = (\ln 2)^2 = 0.48045301\ldots,
$$
$$
\lim_{\delta \to 0^+} \lim_{X \to \infty} \frac{\#\mathcal{U}_B(X; \delta)}{X} = \int_{1/3}^{1/2} \frac{d\alpha_1}{\alpha_1} \int_{(1-\alpha_1)/2}^{\alpha_1} \frac{d\alpha_2}{\alpha_2} = \int_{1/3}^{1/2} \frac{1}{\alpha_1} \ln\!\left(\frac{2\alpha_1}{1-\alpha_1}\right) d\alpha_1 = 0.13382631\ldots
$$
Certified in 80-digit outward-rounded interval arithmetic (`experiments/verify_g1_positive_density.py`, using strict monotonicity $f'(\alpha) > 0$ on $[1/3, 1/2]$): total density lies in $[0.614221, 0.614338]$.

### Step 2: Three-Range Prime Decomposition of $G(m) > 1$
Any $m \in \mathcal{U}_A(X; \delta) \cup \mathcal{U}_B(X; \delta)$ with $G(m) > 1$ has a prime divisor $q \mid G(m)$ falling in one of three ranges:
1. **$q \le Q_0$ (small primes):** By Paper 2 (`v3.0.0`), Theorem 2, $\#\{m \le X : \exists q \le Q_0,\; q \mid G(m)\} = o_{Q_0}(X)$.
2. **$q > X^{\delta/4}$ (ultra-large primes):** By Paper 2 (`v3.0.0`), Theorem 3(1) (`GVal_dvd_digit_sum_sub` + Chebyshev variance on $s_p$), $\#\{m \le X : \exists q > X^{\delta/4},\; q \mid G(m)\} = o(X)$.
3. **$Q_0 < q \le X^{\delta/4}$ (medium-to-large window — closed by Brun–Titchmarsh below):** Every such $q$ divides both $v_{p_1}(m!)$ and $v_{p_2}(m!)$.

### Step 3: $O_\delta(X/(q-1)^2)$ Bound on Region A ($Q_0 < q \le X^{\delta/4}$)
By `regionA_coprime_of_dvd_val`, $q \mid (b p_2 - 1)$ forces $\gcd(b, q) = \gcd(p_2, q) = 1$ and $p_2 \equiv b^{-1} \pmod q$.
For fixed $(b, p_2)$ and fixed $k = \lfloor (b p_1 - 1)/p_2 \rfloor \in [0, \lfloor X / p_2^2 \rfloor]$:
- $p_1$ lies in $I_k = [\frac{k p_2 + 1}{b}, \frac{(k+1)p_2 + 1}{b})$ of length $L = p_2 / b \ge \frac{1}{2} X^{\delta} \gg q^4$;
- $q \mid v_{p_2}(m!) = b p_1 - 1 + S(p_2, k)$ forces $p_1 \equiv r_k := b^{-1}(1 - S(p_2, k)) \pmod q$. If $q \mid r_k$, no prime $p_1 > X^{1/2} > q$ exists; otherwise Montgomery–Vaughan's Brun–Titchmarsh inequality gives at most $\frac{2.02 L}{(q-1)\ln(L/q)} \le \frac{3 L}{\delta (q-1)\ln X}$ primes $p_1 \in I_k$.
- Summing over $0 \le k \le \lfloor X/p_2^2 \rfloor$ (using $(\lfloor X/p_2^2 \rfloor + 1) L \le \frac{2X}{b p_2}$): at most $\frac{6 X}{\delta b p_2 (q-1) \ln X}$ valid $p_1$ per $(b, p_2)$.
- Summing $1/p_2$ over dyadic blocks $(P, 2P] \subset [\frac{1}{2} X^\delta, X^{1/2}]$ with $p_2 \equiv b^{-1} \pmod q$ via Brun–Titchmarsh gives $\sum 1/p_2 \le \frac{C_1(\delta)}{q-1}$.
- Summing $1/b$ over $1 \le b \le X^{1/2}$ gives $\le \ln X$, which cancels the $\frac{1}{\ln X}$ from $p_1$ exactly:
$$
\#\bigl\{m \in \mathcal{U}_A(X; \delta) : q \mid \gcd(v_{p_1}(m!), v_{p_2}(m!))\bigr\} \;\le\; \frac{6 C_1(\delta)}{\delta} \cdot \frac{X}{(q - 1)^2}.
$$

### Step 4: $O_\delta(X/(q-1)^2)$ Bound on Region B ($Q_0 < q \le X^{\delta/4}$)
On $\mathcal{U}_B(X; \delta)$, $v_{p_1}(m!) = b p_2 - 1 + u$ with $u = \lfloor (b p_2 - 1)/p_1 \rfloor \in [1, p_1 - 1]$, so $p_1 \in J_u := (\frac{b p_2 - 1}{u + 1}, \frac{b p_2 - 1}{u}]$ of length $|J_u| < \frac{b p_2}{u^2}$ and $p_2 \le P_{\max} := \frac{\sqrt{2 u (X + 1)}}{b}$.
- **Case 1 ($\gcd(b, q) = 1$):** $q \mid (b p_2 - 1 + u)$ forces $u \not\equiv 1 \pmod q$ and $p_2 \equiv b^{-1}(1 - u) \pmod q$. Since $|J_u|/L \approx p_1^2 / p_2^2 \ge X^{2\delta} \gg 1$, summing Brun–Titchmarsh over $k$-subintervals intersecting $J_u$ gives $\ll_\delta \frac{b p_2}{u^2 (q-1) \ln X}$ valid $p_1$. Summing $p_2 \le P_{\max}$ with $p_2 \equiv b^{-1}(1-u) \pmod q$ gives $\ll_\delta \frac{P_{\max}^2}{(q-1)\ln X} = \frac{2 u (X+1)}{b^2 (q-1)\ln X}$, hence $\ll_\delta \frac{X}{b u (q-1)^2 (\ln X)^2}$. Summing $\sum_{b \le X} \frac{1}{b} \sum_{u \le X} \frac{1}{u} \ll (\ln X)^2$ cancels $(\ln X)^2$ cleanly, yielding $O_\delta(X / (q-1)^2)$.
- **Case 2 ($q \mid b$, write $b = q b'$):** $q \mid v_{p_1}(m!)$ forces $u \equiv 1 \pmod q$, and $q \mid v_{p_2}(m!)$ forces $S(p_2, k) \equiv 1 \pmod q$. Since $J_u$ intersects $N_k \approx p_1^2/p_2^2 \ge X^{2\delta} \gg q$ consecutive $k$-intervals and $S(p_2, k)$ increases by $+1$ per step inside every block of length $p_2 \gg q$, at most $O(N_k / q)$ values of $k$ hit $1 \pmod q$. Each $I_k$ holds $\ll_\delta \frac{L}{\ln X}$ primes $p_1$, giving $\ll_\delta \frac{|J_u|}{q \ln X} \le \frac{b' p_2}{u^2 \ln X}$. Summing all primes $p_2 \le P_{\max} = \frac{\sqrt{2u(X+1)}}{q b'}$ gives $\ll_\delta \frac{u X}{q^2 (b')^2 \ln X}$, hence $\ll_\delta \frac{X}{q^2 b' u (\ln X)^2}$; summing over $b', u \le X$ yields $O_\delta(X / q^2)$.

### Step 5: Conclusion
Summing Steps 3 & 4 over all primes $Q_0 < q \le X^{\delta/4}$ yields
$$
\limsup_{X \to \infty} \frac{\#\bigl((\mathcal{U}_A(X;\delta) \cup \mathcal{U}_B(X;\delta)) \cap \{G(m) > 1\}\bigr)}{X}
\;\le\; \sum_{q > Q_0} \frac{C(\delta)}{(q - 1)^2} \;\ll_\delta\; \frac{1}{Q_0}.
$$
Letting $Q_0 \to \infty$ (with $\delta > 0$ fixed) proves that almost every $m \in \mathcal{U}_A(X; \delta) \cup \mathcal{U}_B(X; \delta)$ satisfies $G(m) = 1$; letting $\delta \to 0^+$ yields $\underline{\operatorname{dens}}\{m : G(m) = 1\} \ge 0.61427933\ldots$. $\square$

---

## 4. Structural Companion Result: Scaled-Brocard Equivalence of $144 + n! = y^2$

In the same Lean 4 module (`Erdos1108.shifted_brocard_reduction_144`), we machine-check that for every $n \ge 9$, the sole remaining $r = 3, n_1 \ge 2$ perfect-power tail $4! + 5! + n! = 144 + n! = y^2$ is **algebraically equivalent** to the scaled Brocard–Ramanujan consecutive-product equation
$$
y = 12(2a + 1), \qquad a(a + 1) = \frac{n!}{576},
$$
just as Brocard's equation $1 + n! = y^2$ ($n \ge 4$) is equivalent to $a(a + 1) = n! / 4$. This formally explains why the sole surviving $r = 3, n_1 \ge 2$ square tail sits at the exact Brocard–Ramanujan difficulty barrier.

For further analytic structure on scaled Brocard–Ramanujan equations $n! = C a(a+1)$ (polylogarithmic solution counts, Pell indices, Rédéi rank bounds, and deterministic sieving through $2 \times 10^8$), see [`docs/BROCARD_PELL_STRUCTURE.md`](BROCARD_PELL_STRUCTURE.md).
