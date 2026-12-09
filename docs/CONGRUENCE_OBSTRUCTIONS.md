# Stage 2: Congruence Stripping — Wilson and Generalized Quotient Obstructions for Erdős Problem #1108

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)

---

## 1. Machine-Checked Congruence Obstruction Theorems (Lean 4, Tier 1)

All six theorems below are formally proved with zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]` in [`lean/Erdos1108Certs/CongruenceObstructions.lean`](../lean/Erdos1108Certs/CongruenceObstructions.lean) (audited in `AuditCoreCheck.lean`, **76/76** core declarations):

1. **Wilson Congruence (`factSum_mod_prime_of_min_eq_pred`):**
   If $p$ is prime and $S \subset \mathbb{N}_{\ge 1}$ is nonempty with $\min S = p - 1$, then $F(S) \equiv -1 \pmod p$.
2. **Exact $2$-adic Wilson Power Obstruction (`wilson_obstruction_pow`):**
   If $p$ is an **odd** prime ($p \ge 3$), $\min S = p - 1$, $k \ge 1$, and $F(S) = y^k$, then
   $$
   v_2(k) < v_2(p - 1).
   $$
   *(Verified as an exact iff over $(\mathbb{Z}/p\mathbb{Z})^\times$ across all 2,205 pairs of odd primes $p < 200$ and $2 \le k \le 50$; the hypothesis $p \neq 2$ is necessary since $1! = 1^2$.)*
3. **Half-of-Primes Square / Even-Power Exclusion (`wilson_not_even_pow_of_mod_four_eq_three`):**
   If $p \equiv 3 \pmod 4$ is prime, $\min S = p - 1$, and $2 \mid k$, then $F(S)$ is never a $k$-th power (in particular, never a square).
4. **Generalized Wilson–Kummer Quotient Congruence (`factSum_div_pow_mod_prime_of_min_eq_mul_sub_one`):**
   For any prime $p$, $1 \le a \le p$, and nonempty $S$ with $\min S = a p - 1$:
   $$
   p^{a - 1} \mid F(S) \qquad \text{and} \qquad \frac{F(S)}{p^{a - 1}} \equiv (-1)^a (a - 1)! \pmod p.
   $$
5. **Generalized Quotient Power Obstruction (`quotient_obstruction_pow`):**
   For any prime $p$, $1 \le a < p$, $\min S = a p - 1$, and $k \ge 2$, if $F(S) = y^k$ then **both** $k \mid (a - 1)$ (valuation locking) **and** $(-1)^a (a - 1)!$ is a $k$-th power residue modulo $p$.
6. **Concrete Non-Square Family Where Valuation Locking Fails (`quotient_not_sq_three_mul_prime`):**
   When $\min S = 3p - 1$, we have $v_p((3p - 1)!) = 2$, so square valuation locking fails. Nevertheless, for every prime $p \equiv 5 \text{ or } 7 \pmod 8$, $\frac{F(S)}{p^2} \equiv (-1)^3 2! = -2 \pmod p$ is a quadratic nonresidue, so $F(S)$ is **never a square**.

### General Base-$p$ Formula (Gauss–Wilson / Anton Quotient Unit)
More generally, for **any** $m \ge 1$ and any odd prime $p \mid (m + 1)$ with base-$p$ expansion $m = \sum_{j \ge 0} d_j p^j$ ($d_0 = p - 1$), every nonempty $S$ with $\min S = m$ has $v_p(F(S)) = v_p(m!)$ and
$$
\frac{F(S)}{p^{v_p(m!)}} \equiv u_p(m) \coloneqq (-1)^{v_p(m!)} \prod_{j \ge 0} d_j! \pmod p
$$
(cross-checked across 796 exact cases and verified 10/10 against an independent pure-Python oracle up to $X = 10{,}000$). Thus, even when $q \mid v_p(m!)$, $q$-th powers are excluded whenever $q \mid (p - 1)$ and $u_p(m)^{(p - 1)/q} \not\equiv 1 \pmod p$.

---

## 2. Exact Unexcluded-Set Scan Up to $X = 10^8$ (Tier 3)

Computed deterministically in `59.2s` by [`experiments/congruence_strip_scan.c`](../experiments/congruence_strip_scan.c) via [`experiments/run_congruence_strip_scan.py`](../experiments/run_congruence_strip_scan.py) (archived in [`experiments/congruence_strip_1e8.json`](../experiments/congruence_strip_1e8.json)):

- **$U_{\mathrm{sq}}(X)$**: integers $m \in [1, X]$ surviving **all** square ($k = 2$) obstructions (valuation locking + Wilson $p \equiv 3 \pmod 4$ + Gauss–Wilson quotient Legendre symbols).
- **$U_{\mathrm{all}}(X)$**: integers $m \in [1, X]$ surviving at least one exponent $k \ge 2$ after combining $G(m) = 1$ valuation locking and Gauss–Wilson $q$-th power nonresidue stripping.

| $X$ | Prime $p \equiv 1 \pmod 4$ (or $2$) | Composite Square Survivors | Extra Killed by Quotient ($k=2$) | $|U_{\mathrm{sq}} \cap [1, X]|$ | $\dfrac{|U_{\mathrm{sq}}|}{X/(2\ln X)}$ | $|U_{\mathrm{all}} \cap [1, X]|$ | $\dfrac{|U_{\mathrm{all}}|}{X/\ln X}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^3$ | $81$ | $73$ | $119$ | $154$ (`15.40%`) | `2.128` | $282$ (`28.20%`) | `1.948` |
| $10^4$ | $610$ | $481$ | $1{,}195$ | $1{,}091$ (`10.91%`) | `2.010` | $2{,}070$ (`20.70%`) | `1.907` |
| $10^5$ | $4{,}784$ | $3{,}677$ | $11{,}860$ | $8{,}461$ (`8.46%`) | `1.948` | $16{,}393$ (`16.39%`) | `1.887` |
| $10^6$ | $39{,}176$ | $32{,}174$ | $114{,}582$ | $71{,}350$ (`7.14%`) | `1.972` | $139{,}196$ (`13.92%`) | `1.923` |
| $10^7$ | $332{,}181$ | $288{,}303$ | $1{,}111{,}869$ | $620{,}484$ (`6.20%`) | `2.000` | $1{,}209{,}929$ (`12.10%`) | `1.950` |
| $2\times 10^7$ | $635{,}171$ | $561{,}686$ | $2{,}201{,}536$ | $1{,}196{,}857$ (`5.98%`) | `2.012` | $2{,}331{,}137$ (`11.66%`) | `1.960` |
| $5\times 10^7$ | $1{,}500{,}453$ | $1{,}365{,}842$ | $5{,}428{,}911$ | $2{,}866{,}295$ (`5.73%`) | `2.033` | $5{,}574{,}749$ (`11.15%`) | `1.976` |
| $10^8$ | $2{,}880{,}505$ | $2{,}668{,}192$ | $10{,}762{,}730$ | $5{,}548{,}697$ (`5.55%`) | `2.044` | $10{,}782{,}881$ (`10.78%`) | `1.986` |

### Key Empirical Finding & Honest Asymptotic Boundary
1. **Substantial finite-scale stripping:** At $X = 10^8$, Gauss–Wilson quotient congruence alone removes **`10,762,730`** composite indices (`10.76%` of $[1, 10^8]$) that survived square valuation locking, and **`12,694,678`** composite indices (`12.69%`) for simultaneous all-$k$ exclusion.
2. **Why $|U_{\mathrm{sq}}| / (X / (2\ln X))$ drifts slowly *upward* (`1.948` $\to$ `2.044`):** For each odd prime factor $p \mid (m + 1)$, surviving both $2 \mid v_p(m!)$ and $\bigl(\frac{u_p(m)}{p}\bigr) = +1$ has heuristic probability $\approx 1/4$. By Selberg–Delange, $\sum_{n \le X} 4^{-\omega(n)} \asymp X / (\ln X)^{3/4}$, which decays **slower** than $X / (2\ln X)$ by $(\ln X)^{1/4}$. Thus the data up to $10^8$ is consistent with composite square survivors asymptotically dominating $X/(2\ln X)$ at order $X / (\ln X)^{3/4}$ unless stronger obstructions (e.g., higher prime-power moduli or $2$-adic mod $4$/$8$ units) are added.
3. **Honest boundary:** What is strictly proved here (Tier 1) is the existence of these infinite obstruction families; what is observed (Tier 3) is the exact count of $U$ up to $10^8$. Proving any quantitative power-of-$\ln X$ upper bound on $|U \cap [1, X]|$ remains open (Stage 3).
