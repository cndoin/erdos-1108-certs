# The Complete Structural Boundary of Erdős Problem #1108

> **Later result on this branch.** The open-tail labels below describe the earlier draft. [The spectral Lean extension](../spectral/README.md) now classifies $144+n!$ as a square exactly for $n=7$. It also proves finiteness for **all** powerful values of $c+n!$ for each fixed $c>0$, in particular $c=1,8,144$. It does not enumerate the non-power powerful values or formalize the earlier analytic prefix reductions.

> 未审阅草稿：不得引用，不得并入 main，直到有独立审阅记录。

> **Review & Evidence Tier Status:** The algebraic/structural theorems in `CubeTailClosure.lean`, `PrefixLocking.lean`, and `GeneralREffective.lean` are machine-checked in Lean 4 (Tier 1; full `Erdos1108Core` library is now **76 / 76** declarations in `AuditCoreCheck.lean`, **77 / 77** in `AuditCheck.lean`). The newly added analytic frontier extensions below (uniform fixed/growing-prefix power-class bounds, effective Chebotarev/Stark bounds, Matomäki–Radziwiłł $E(X) \ll X/(\ln X)^{1/250}$, $|S| \gg \ln m$, support counts $2^{(1-\sigma+o(1))m}$, and $r = 4$ cutoff $e^{2601}$) are **Tier 2 paper drafts, pending independent peer review**.

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Zenodo Concept DOI:** [`10.5281/zenodo.24953012`](https://doi.org/10.5281/zenodo.24953012) (`v2.0.0`: [`10.5281/zenodo.24982309`](https://doi.org/10.5281/zenodo.24982309), `v3.0.0`: [`10.5281/zenodo.24982447`](https://doi.org/10.5281/zenodo.24982447))  
**Verification Standard:** Every algebraic and structural theorem below is machine-checked in Lean `v4.36.0` / Mathlib `fc4f59e5` (**59 / 59** Core theorems in `AuditCoreCheck.lean`, **60 / 60** Full library in `AuditCheck.lean`, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`). Every explicit analytic constant is verified in **80-digit outward-rounded interval arithmetic** (`mpmath.iv`, `python -O` safe).

---

## Executive Summary: What Is Completely Proved vs. The Exact Irreducible Frontier

Let $A = \bigl\{ F(S) := \sum_{n \in S} n! : \emptyset \neq S \subset \mathbb{N}_{\ge 1} \text{ finite} \bigr\}$ be the set of finite sums of distinct positive factorials (matching Brindza–Erdős 1991 and `google-deepmind/formal-conjectures`). Erdős Problem #1108 asks whether $A$ contains only finitely many $k$-th powers ($k \ge 2$) and only finitely many powerful (2-full) numbers.

Because $1!+n!=1+n!\in A$ for $n\ge2$, a positive answer to the square question in Erdős #1108 implies that Brocard's equation $1+n!=y^2$ has only finitely many solutions. The table records results for restricted families and the estimates available for general families.

| Regime of $S = \{n_1 < \dots < n_r\}$ | Status | Complete Characterization / Sharp Bound | Verification Tier |
|---|---|---|---|
| $r = 1$ ($n!$) | **Completely Solved** | Only $\{1\} \mapsto 1$ is powerful / $k$-th power. | Classical (Bertrand) |
| $r=2$, $n_1=1$, $k\ge3$ | **No solutions** | $1+n!$ is never a $k$-th power for $n\ge2$ and $k\ge3$. | Erdős–Obláth (1937) and Pollack–Shapiro (1973) |
| $r = 2$, $n_1 \ge 2$ ($n_1! + n_2!$) | **Completely Solved** | Only $(2,3) \mapsto 8 = 2^3$ and $(4,5) \mapsto 144 = 12^2$ (all powerful & all $k \ge 2$). | Paper 1 Thm 4 + Lean 4 + 80-digit `iv` |
| **$r = 3$, $n_1 \ge 2$, ALL $k \ge 3$** | **Restricted classification; the Brocard-type square tail remains open** | **Only $(2,3,4) \mapsto 32 = 2^5$ and $(2,3,5) \mapsto 128 = 2^7$.** In particular **$8 + n! = y^3$ has 0 solutions for all $n \ge 4$** and **$144 + n! = y^k$ has 0 solutions for all $k \ge 3$**. | **Theorem 1 below** (`CubeTailClosure.lean` + `ShiftedTails.lean` + BMOR 2018 + 80-digit `iv` + $10^6$ sieve) |
| $r = 3$, $n_1 \ge 2$, $k = 2$ (squares) | **Reduced to 1 Equation** | Unconditionally reduced to the single Brocard-type tail **$144+n_3!=y^2$** ($n_3\ge6$). The only solution through $n_3\le2\times10^8$ is $n_3=7$ ($72^2$). | Paper 1 Thm 5 + `ShiftedTails.lean` + [C11 sieve](../experiments/shifted_tails_2e8_summary.json) |
| $r = 3$, $n_1 \ge 2$, non-power powerful | **Reduced to 2 Tails** | Unconditionally reduced to $8 + n_3!$ and $144 + n_3!$ (the two known powers $32,128$ are excluded from this non-power case). | Paper 1 Thm 5 + Theorem 1 below |
| **Arbitrary fixed prefix $P$, arbitrary suffix $T$** | **Necessary condition** | **Hereditary Prefix-Locking Theorem:** $P$ can generate infinitely many powerful (resp. $k$-th power) sums $F(P \sqcup T)$ with $\min T \to \infty$ **only if $F(P)$ itself is powerful (resp. a $k$-th power)**; every tail exponent must divide $G_{\text{pref}}(P) = \gcd_{p \mid F(P)} v_p(F(P))$. | **Theorem 2 below** (`PrefixLocking.lean`, 100% Lean 4) |
| **Arbitrary cardinality $r\ge2$, $m=n_1\ge2$** | **Unconditional lower bounds on the number of terms** | Powerful sums require $r\ge(19/40-o(1))\ln m/\ln\ln m$. Outside a set of $O_{\epsilon,A}(X/(\ln X)^A)$ indices in $[X,2X)$ this improves to $r>(19/20-\epsilon)\ln m/\ln\ln m$. | Theorem 3 uses the Lean locking lemmas and short-interval prime bounds of Baker–Harman–Pintz and Jia. |
| **Perfect powers of any exponent, $m=n_1\ge2$** | **Logarithmic lower bound on the number of terms** | For an absolute $c_0>0$ and every integer $H\in[m^{3/4},m^{7/8}]$, the support meets $[m+c_0H,m+H)$ for sufficiently large $m$. In particular $r\gg\ln m$ uniformly in the power exponent. | Theorem 3 uses the prime bands on which the factorial valuation rises at the prefix cutoff. |
| Arbitrary $S$, starting index $m = \min S$ | **Positive-Density Exclusion** | $\mathcal{F}_k$ has exact density $\frac{k-1}{k}\ln 2$; $\mathcal{E}_2$ has exact density $\frac{1}{4}$; all-exponent $G(m) = 1$ has unconditional positive lower density. | Paper 1 Thms 1–3 + Paper 2 (`v3.0.0`) Thms 1–3 |
| Variable-$r$ large top gap (under ABC) | **Conditionally Solved** | Under ABC, finitely many $k$-th powers with $n_r - n_{r-1} \ge (1/k + \delta) n_r$ and powerful sums with $n_r - n_{r-1} \ge (1/2 + \delta) n_r$. | `ABCBoundary.lean` + `MILESTONES_2_3_4_REPORT.md` §2 |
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

### The two-term higher-power case starting with $1!$

There are no solutions of $1+n!=y^k$ with $n\ge2$ and $k\ge3$. The case $n=2$ gives $3$. For $n\ge3$, if an odd prime $q$ divides $k$, apply the coprime difference result of Erdős and Obláth to $n!=(y^{k/q})^q-1^q$. If $k$ is a power of two, then $4\mid k$ and the equation reduces to $n!=(y^{k/4})^4-1$. Pollack and Shapiro exclude this quartic equation. These results leave the square and general powerful questions for $1+n!$ open. [Erdős–Obláth (1937)](https://www.renyi.hu/~p_erdos/1937-09.pdf) · [Pollack–Shapiro (1973)](https://doi.org/10.1002/cpa.3160260303) · [Berend–Harmse, p. 1741](https://doi.org/10.1090/S0002-9947-05-03780-3)

Combined with Paper 1, Theorem 4 for smallest index at least two, this gives the full two-term classification for $k\ge3$. The only solution in positive integers $n_1<n_2$, $y$, and $k\ge3$ is $(n_1,n_2,y,k)=(2,3,2,3)$.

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

### Lower bounds on the largest index of a suffix

Fix a positive integer $c$ and an exponent $k\ge3$. Let $T$ be any nonempty finite set of positive indices with $m=\min T$ and $N=\max T$. Consider
$$
y^k=c+\sum_{n\in T}n!.
$$
As $m\to\infty$, prefix locking forces $c=b^k$ for some positive integer $b$. Indeed, for each $p\mid c$ and sufficiently large $m$, $v_p(m!)>v_p(c)$, so $v_p(y^k)=v_p(c)$. The case $c=1$ corresponds to $b=1$. Write $V=y^k-b^k$ and note that $m!\mid V$ and $V<2N!$ for $N\ge3$. These bounds hold for any number of terms in $T$.

**Exponents with an odd prime divisor.** More generally, for any divisor $d\mid k$ put
$$
\delta_{k,d}=\prod_{\substack{q\mid k\\v_q(d)<v_q(k)}}
\left(1-\frac{1}{\varphi(q^{v_q(d)+1})}\right),
$$
where $q$ runs over primes. The necessary inequality is
$$
\ln N!\ \ge\ \frac{k\delta_{k,d}}{d}\,m\ln m-O_{c,k}(m).
$$
For a prime $p\nmid bk$ dividing $V$, the order of $y/b$ in $\mathbb F_p^\times$ divides $\gcd(k,p-1)$. If $\gcd(k,p-1)\mid d$, then $y^d\equiv b^d\pmod p$. The quotient $(y^k-b^k)/(y^d-b^d)$ is congruent to $(k/d)b^{k-d}\not\equiv0\pmod p$, so the entire $p$-power in $m!$ divides $y^d-b^d$. Among the reduced residue classes modulo $k$, the proportion satisfying $\gcd(k,p-1)\mid d$ is $\delta_{k,d}$ by CRT. At a prime $q$ with $v_q(d)<v_q(k)$ this condition excludes $p\equiv1\pmod{q^{v_q(d)+1}}$.

By the prime number theorem in those fixed progressions with error $O_k(x/(\ln x)^2)$ for the logarithmically weighted prime count, partial summation gives $\sum \ln p/p=\delta_{k,d}\ln m+O_k(1)$ over the allowed primes $p\le m$. Legendre's formula gives $v_p(m!)=m/p+O(1+m/p^2)$, so the log of the required divisor of $y^d-b^d$ is $\delta_{k,d}m\ln m+O_{c,k}(m)$. The other bound follows from $y^d-b^d\le(c+2N!)^{d/k}$. [Prime number theorem for a fixed modulus](https://kskedlaya.org/ant/chapter-5.html)

If $k$ has any odd prime divisor, taking $d=\gcd(k,2)$ gives $k\delta_{k,d}/d\ge3/2$. Each odd prime power $q^a\mid k$ with $a=v_q(k)$ contributes $q^a(q-2)/(q-1)\ge3/2$. The factor at $2$ is $1$ for odd $k$ and $2^{\max(0,v_2(k)-2)}$ for even $k$. In particular, for any fixed $\varepsilon>0$, a suffix with $N\le(3/2-\varepsilon)m$ is excluded for all sufficiently large $m$. For $k=9$ the same calculation gives $k\delta_{k,1}=9/2$.

**Powers of two.** For $k=2^a\ge4$ there is a positive second-order term even when $k=4$. With $\chi_4$ the nonprincipal character modulo $4$, define the convergent sum
$$
S_4=\sum_{p\ \mathrm{odd}}\frac{\chi_4(p)\ln p}{p-1}.
$$
Then
$$
\ln N!\ \ge\ \frac{k}{4}\left(\ln m!+(\ln 2-S_4)m\right)-o_{c,k}(m),
\qquad S_4<0 .
$$
For every odd $p\equiv3\pmod4$ with $p\nmid b$, the order argument puts the full $p$-power of $m!$ into $y^2-b^2$. For $p\mid b$, take $m$ sufficiently large that $v_p(y)=v_p(b)=u$. After removing $p^u$ from both bases, every factor $y_0^{2^j}+b_0^{2^j}$ with $j\ge1$ is a sum of two nonzero squares modulo $p\equiv3\pmod4$ and is a unit. Thus $v_p(y^2-b^2)=v_p(V)-(k-2)u$. At $p=2$ the same factorization, with odd normalized bases, gives $v_2(y_0^{2^j}+b_0^{2^j})=1$ for $j\ge1$. In total, the logarithmic loss from these finitely many primes is bounded in terms of $c,k$.

The prime number theorem modulo $4$ gives $\vartheta_{\chi_4}(x):=\sum_{p\le x}\chi_4(p)\ln p=O(x/(\ln x)^2)$. It follows that
$$
\frac1m\sum_{p\le m}\chi_4(p)v_p(m!)\ln p\longrightarrow S_4.
$$
For the first terms $\lfloor m/p\rfloor$ in Legendre's formula, partial summation on each dyadic interval $(U,2U]$ gives a tail bound $O(m/(\ln U)^2)$ using that $\lfloor m/p\rfloor$ decreases. Summing over dyadic intervals above a fixed $z$ gives $O(m/\ln z)$. The terms with $p^j$, $j\ge2$, are dominated after normalization by the convergent sum $\sum_p\ln p/(p(p-1))$. The fixed-prime limits follow from $v_p(m!)/m\to1/(p-1)$, giving the displayed limit. Comparing the absolutely convergent Euler logarithmic derivative at $s>1$ with the series at $1$ by partial summation gives
$$
S_4=-\frac{L'(1,\chi_4)}{L(1,\chi_4)}
-2\sum_{p\equiv3\ (\mathrm{mod}\ 4)}\frac{\ln p}{p^2-1}<0.
$$
Here $L(1,\chi_4)=\pi/4$ and $L'(1,\chi_4)>0$ by the alternating series with decreasing terms $\ln(2j+1)/(2j+1)$ for $j\ge1$, starting with $+\ln3/3$.

Consequently the $2$-power and the primes $3\pmod4$ in $m!$ contribute
$$
\tfrac12\ln m!+\tfrac12(\ln 2-S_4)m+o(m)
$$
to $\ln(y^2-b^2)$, since $v_2(m!)/m\to1$. The upper bound $y^2-b^2\le(c+2N!)^{2/k}$ proves the claimed inequality.

For $k=4$ this gives $N-m\ge(\ln2-S_4-o(1))m/\ln m$. Indeed, if $N-m=O(m/\ln m)$ then $\ln(N!/m!)=(1+o(1))(N-m)\ln m$; for larger gaps the necessary bound is automatic. In particular every fixed $c$ admits only finitely many solutions to $c+n!=y^4$. The argument gives no such single-index finiteness result for $k=2$.

**Second-order separation for cubes.** For a fixed positive prefix $c$, any cube solution with large $m$ satisfies
$$
N\ge \frac32m+(\mu_3-o(1))\frac{m}{\ln m},\qquad
\mu_3=\frac32\left(\frac{\ln3}{2}-S_3-\ln\frac32\right)>1,
\qquad
S_3=\sum_{p\ne3}\frac{\chi_3(p)\ln p}{p-1},
$$
where $\chi_3$ is the nonprincipal character modulo $3$. The same bound holds for any power with exponent divisible by three.

Write $c=b^3$ by prefix locking and $V=y^3-b^3$. For $p\equiv2\pmod3$, the full power of $p$ in $m!$ divides $y-b$ up to a bounded loss at primes dividing $b$. Indeed, for such $p\mid b$, normalize both bases by their common power $p^{v_p(b)}$. The cube map modulo $p$ is injective, and the quotient of the cube difference by the difference of the bases is a unit after normalization. At $p=3$, the same normalization followed by lifting the exponent gives $v_3(y-b)=v_3(V)-2v_3(b)-1$. Thus
$$
\ln(y-b)\ge \tfrac12\ln m!
 +\tfrac12\left(\tfrac12\ln3-S_3\right)m-o(m).
$$
Here the proof of the weighted prime limit for $\chi_4$ applies with $\chi_3$, and $v_3(m!)/m\to1/2$. Likewise the Euler logarithmic derivative gives $S_3=-L'(1,\chi_3)/L(1,\chi_3)-2\sum_{p\equiv2\ (3)}\ln p/(p^2-1)$. We have $L(1,\chi_3)>0$ by grouping the terms at $3j+1$ and $3j+2$. In the derivative series, the initial terms $\ln2/2$ and $-\ln4/4$ cancel, and the remaining pairs $\ln(3j+2)/(3j+2)-\ln(3j+4)/(3j+4)$ for $j\ge1$ are positive. This proves $S_3<0$.

Since $\ln N!\ge3\ln(y-b)-O_c(1)$, comparison with $\ln(\lfloor3m/2\rfloor!)=\tfrac32\ln m!+\tfrac32m\ln(3/2)+O(\ln m)$ gives the stated bound. In this comparison, if $N-(3/2)m=O(m/\ln m)$, the factorial logarithms differ by $(N-3m/2)\ln m+o(m)$. The first-order bound with the $O_c(m)$ error already rules out a larger negative difference, and a larger positive difference satisfies the displayed claim. The terms at $p=2,5$ in the Euler expression give $-S_3>2\ln2/3+\ln5/12$. Along with $\tfrac12\ln(4/3)>1/8$, $\ln2>2/3$ and $\ln5>4/3$, this gives $\mu_3>\tfrac32(1/8+4/9+1/9)>1$.

**Uniform bounds for a varying exponent.** Put $d(k)=\gcd(k,2)$ and $f(k)=k\delta_{k,d(k)}/d(k)$. Fix $A\ge0$. For $c=1$, if $N\le m(\ln m)^A$ and $1+\sum_{n\in T}n!=y^k$ with $k\ge2$, then
$$
f(k)\le(1+o_A(1))\frac{\ln N!}{m\ln m}
=(1+o_A(1))\frac{N}{m}
$$
as $m\to\infty$, uniformly over $k$ and over all suffix sets $T$. In particular,
$$
k\ll_A \frac Nm\ln\ln(9N/m).
$$
For any fixed $\Lambda\ge1$, all solutions with $N\le\Lambda m$ and sufficiently large $m$ have exponents in the finite set of $k\ge2$ with $f(k)\le\Lambda$. The same finite list, further restricted by $c=b^k$, applies for fixed $c>1$ by prefix locking and the fixed-exponent bound above.

To prove uniformity for $c=1$, write $V=\sum_{n\in T}n!=y^k-1$. We have $\ln(1+V)=O_A(m(\ln m)^{A+1})$, so $y\ge2$ first gives $k=O_A(m(\ln m)^{A+1})$. For large $m$, $y$ is odd. For odd $k$, $v_2(V)=v_2(y-1)$. For even $k$,
$$
v_2(V)=v_2(y-1)+v_2(y+1)+v_2(k)-1
\le \log_2(y+1)+v_2(k),
$$
since one of $y-1$ and $y+1$ has valuation one. In either case $v_2(m!)\le \log_2(y+1)+O_A(\ln m)$ by the preliminary bound on $k$. Since $v_2(m!)=m+O(\ln m)$, this forces $\ln y\gg m$ and hence $k=O_A((\ln m)^{A+1})$.

Let $d=d(k)$ and $\delta=\delta_{k,d}$. For $p\nmid k$ with $\gcd(k,p-1)\mid d$, the full $p$-power in $m!$ divides $y^d-1$. The allowed reduced classes modulo $k$ have proportion $\delta$. Set $U=\exp((\ln m)^{1/4})$. For $U\le t\le m$ and large $m$, $k\le(\ln t)^{4A+8}$. Apply Siegel–Walfisz to the logarithmically weighted prime count in each allowed class, with error $O_A(t/(\ln t)^E)$ for fixed $E>4A+9$. Summing over at most $k$ classes and partially summing against $1/t$ on $[U,m]$ gives the main term $\delta\ln(m/U)$ and error $O_A(k/(\ln U)^{E-1})=o(1)$. The primes at most $U$ contribute $O(\ln U)$ by the full prime sum. The resulting weighted prime sum is
$$
\sum_{\substack{p\le m,\ p\nmid k\\\gcd(k,p-1)\mid d}}\frac{\ln p}{p}
=\delta\ln m+O_A((\ln m)^{1/4}).
$$
Legendre's formula, with total logarithmically weighted error $O(m)$ when replacing $v_p(m!)$ by $m/p$, yields
$$
\ln(y^d-1)\ \ge\ \delta m\ln m-O_A(m(\ln m)^{1/4}).
$$
[Siegel–Walfisz theorem](https://kskedlaya.org/ant/chapter-11.html)

For odd primes $q\mid k$, each factor in $\delta$ differs from $1-1/q$ by the ratio $1-1/(q-1)^2$, whose product over all odd primes is positive. The factor at $2$, if present, is at least $1-1/2$. Thus $\delta\gg\varphi(k)/k\gg1/\ln\ln(3k)$. For the last bound, use the Mertens product over primes up to $\ln k$. The larger prime divisors of $k$ contribute a factor bounded away from zero, since there are at most $\ln k/\ln\ln k$ of them. Hence the error above is uniformly $o(\delta m\ln m)$. Now $\ln(y^d-1)\le(d/k)\ln(1+V)$ and $\ln(1+V)\le\ln N!+O(1)$, proving the estimate for $f(k)$. The bound $f(k)\gg k/\ln\ln(3k)$ first gives $k\ll_A(N/m)^2$, and substitution gives the stated sharper bound for $k$. For fixed $\Lambda$ this bounds $k$ independently of $m$, so the uniform $o(1)$ excludes every exponent with $f(k)>\Lambda$ once $m$ is large.

**Consequences for short suffixes.** For $N\le3m/2+m/\ln m$ and sufficiently large $m$, the only possible exponent $k\ge3$ is $k=4$. Indeed, for large $m$ this width has $N/m\le7/4$, and the factor formula leaves only $3,4,6,12$ among $k\ge3$ with $f(k)\le7/4$. The second-order cube bound excludes $3,6,12$ throughout the narrower width. If $c$ is not a fourth power, prefix locking then excludes every exponent $k\ge3$ in this width range. If $c$ is a fourth power, the quartic estimate above excludes the remaining exponent whenever $N-m\le B m/\ln m$ for any fixed $B<\ln2-S_4$. The coefficient $\ln2-S_4>1$ already follows from the terms at $p=3,7$, since $\ln2+\ln3/4+\ln7/24>1$.

The odd-prime order argument is related to the cyclotomic prime restrictions used by [Kihel and Luca, *Variants of the Brocard–Ramanujan equation*](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.631/). Here the divisibility uses the smallest suffix index and the size bound uses the largest.

### Powers when the prefix is itself a growing power

Let $q\ge3$ be a fixed odd prime, and let the positive integer $b$ vary with the tail. Suppose $y^q=c+V$, where $c=b^q$, $V=\sum_{n\in T}n!>0$, $m=\min T$ and $N=\max T$. Then, with a constant independent of $b$,
$$
\ln N!+(q-1)\ln c
\ \ge\ q\,\frac{q-2}{q-1}\,m\ln m-O_q(m).
$$
Thus, if $c$ is a sum of distinct factorials with largest index $M$, it is impossible for a single-term suffix $n!$ to give a $q$-th power when
$$
M\le \left(\frac{q^2-3q+1}{(q-1)^2}-\varepsilon\right)n
$$
for any fixed $\varepsilon>0$ and all sufficiently large $n$. For cubes the coefficient is $1/4$.

Indeed, for $p\not\equiv1\pmod q$ the quotient $(y^q-b^q)/(y-b)$ has valuation at most $(q-1)v_p(b)+\mathbf 1_{p=q}$. If $v_p(y)\ne v_p(b)$, its valuation is exactly $(q-1)\min(v_p(y),v_p(b))$ by factoring out the lower power in each difference. If the valuations are equal, normalize both bases by their common power. For $p\ne q$, the normalized quotient is a unit: the $q$-th power map on the units modulo $p$ is injective, and at coincident bases the quotient is congruent to $q$ times a unit. For $p=q$ the normalized quotient has valuation one at coincident residues by lifting the exponent, and zero otherwise. This argument bounds the loss even when the valuations of the prefix are too large for prefix locking.

All such primes contribute at least
$$
\ln(y-b)\ \ge\
\frac{q-2}{q-1}m\ln m-(q-1)\ln b-O_q(m)
$$
by the fixed-progression prime sum and the bound $m!\mid V$. Since $(y-b)^q\le V<2N!$, the inequality follows. For $m=N=n$ it implies $\ln c\ge[(q^2-3q+1)/(q-1)^2]n\ln n-O_q(n)$. But $\ln c\le\ln(2M!)\le M\ln n+O(1)$ when $M\le n$.

In the fourth-power case $c=b^4$, the analogous bound is
$$
\ln N!+\ln c\ \ge\ \ln m!+(\ln2-S_4)m-o(m),
$$
uniformly in $b$. For odd $p\equiv3\pmod4$, the valuation of $y^2+b^2$ is at most $2v_p(b)$, because a sum of two unit squares is nonzero modulo such a prime. For $p=2$ its valuation is at most $2v_2(b)+1$. Therefore the full factorial weight at these primes, less $2\ln b+\ln2$, goes into $y^2-b^2$. The weighted prime limit above and $(y^2-b^2)^2\le V<2N!$ give the result. In particular, for a single-term suffix $n!$ this excludes any fourth-power prefix with $\ln c\le Bn$ for fixed $B<\ln2-S_4$ and sufficiently large $n$.

**An explicit cube bound and the prefix $27=1!+2!+4!$.** For every $n\ge20{,}000$ and every positive integer $b$ with $\ln b\le n/50$, the value $b^3+n!$ is not a cube. In the prime-weight estimate for Theorem 1, Step 2, use the same lower bound for $\sum_{k\le n}\theta(n/k;3,2)$ and the weight $(v_3(n!)-1)\ln3$. The quotient bound just proved shows that this lower bound for $\ln(y-b)$ loses at most $2\ln b$ in total. Also $\ln(y-b)\le\tfrac13\ln n!$. Thus the verified margin from Step 2, at least $0.049186n$, still exceeds the loss $2\ln b\le0.04n$.

It follows that $27+n!$ is never a cube for $n\ge5$. For $5\le n<20{,}000$, the primes $20011,20023,20029,20047,20071,20089,20101,20107,20113,20143$ give a finite certificate. Each is prime by trial division and is $1\bmod3$. For each prime compute $f_0=1$ and $f_n=n f_{n-1}\bmod p$. Each index in the range has at least one prime with $r=(27+f_n)\bmod p\ne0$ and $r^{(p-1)/3}\not\equiv1\pmod p$. For $n\ge9$, $v_3(27+n!)=3$, so a perfect power would have to be a cube. At $n=5$ the value $147$ has $v_3=1$. At $n=6,7,8$ the values $747,5067,40347$ have $v_3=2$, and each lies strictly between consecutive squares. Therefore $1!+2!+4!+n!$ has no perfect-power values of any exponent $k\ge2$ for $n\ge5$.

### Bounds for unchanged power classes

Let $k\ge2$ be fixed. Suppose $F=c+V$ and $F/c$ is a rational $k$-th power, with $V=\sum_{n\in T}n!>0$, $m=\min T$, and $N=\max T$. Write $c=d b^k$ and $F=d y^k$ with the same $k$-th-power-free part $d$. For any $j\mid k$, the coefficient $\delta_{k,j}$ defined above gives the necessary inequality
$$
\ln N!+(k/j-1)\ln c
\ \ge\ (k/j)\delta_{k,j}m\ln m-O_k(m).
$$
For $k=4$ the second-order bound also extends to this setting:
$$
\ln N!+\ln c\ \ge\ \ln m!+(\ln2-S_4)m-o(m).
$$
Both bounds are uniform in $c$, including its power-free part.

For the first bound, take primes $p\nmid k$ with $\gcd(k,p-1)\mid j$. If the valuations of $y$ and $b$ at $p$ differ, then the quotient $(y^k-b^k)/(y^j-b^j)$ has valuation $(k-j)\min(v_p(y),v_p(b))$. If the valuations agree, divide both bases by their common $p$-power. For the resulting units, a zero of the numerator modulo $p$ forces a zero of the denominator by the order condition. At such a zero the quotient is a unit, being congruent to $(k/j)$ times a unit. If the numerator is nonzero modulo $p$, the quotient is also a unit. Thus the valuation loss is at most $(k-j)v_p(b)$. Because $d(y^k-b^k)=V$ is divisible by $m!$, the selected primes contribute at least
$$
\delta_{k,j}m\ln m-\ln d-(k-j)\ln b-O_k(m)
$$
to $\ln(y^j-b^j)$. Use $(y^j-b^j)^{k/j}\le V/d<2N!/d$ and $\ln c=\ln d+k\ln b$ to finish.

For the second bound, take $p=2$ and $p\equiv3\pmod4$. The loss from $y^2+b^2$ is at most $2v_p(b)+\mathbf 1_{p=2}$ as in the growing fourth-power prefix argument. Hence the factorial weight at these primes, less $\ln d+2\ln b+\ln2$, goes into $y^2-b^2$. The weighted prime limit for $\chi_4$ and $(y^2-b^2)^2\le V/d$ give the stated second-order inequality.

### Changes of odd prime power classes when the prefix grows

For a fixed odd prime $q$, let $\operatorname{pf}_q(a)$ be the positive integer obtained from $a$ by reducing each prime exponent modulo $q$ into $\{0,\ldots,q-1\}$. Let $c,V>0$ with $m!\mid V$, and put $F=c+V$ and $D=\operatorname{pf}_q(Fc^{q-1})$. Thus $D=1$ exactly when $F/c$ is a rational $q$-th power.

**Proposition.** For fixed $q$ and $0<\eta<1/q$, there is $L_{q,\eta}>0$ such that if $D>1$, then uniformly in $c,V,D$,
$$
\ln c+(1/q-\eta)L_{q,\eta}\,m\ln D
\ \ge\ (1/q-\eta)m\ln m-O_{q,\eta}(m).
$$
In particular, if the prefix is a sum of distinct factorials with largest index $M\le(1/q-\delta)m$ for a fixed $0<\delta<1/q$, then for sufficiently large $m$ either $D=1$ or $D>m^{\kappa_{q,\delta}}$ for some $\kappa_{q,\delta}>0$. There is no restriction on the number of suffix terms or their largest index.

For a prime $p\le m$ with $e=v_p(c)<v_p(m!)$, both $c$ and $F$ have valuation $e$ and the units obtained by dividing them by $p^e$ coincide modulo $p$. Writing $Fc^{q-1}=Da^q$, we have $p\nmid D$ and
$$
D(a/p^e)^q\equiv(c/p^e)^q\pmod p.
$$
Thus $D$ is a $q$-th power modulo $p$. Every prime $p\le m$ for which $X^q-D$ has no root modulo $p$ therefore has $v_p(c)\ge v_p(m!)$.

To estimate the weight of such primes, take $K=\mathbb Q(\zeta_q)$ and $L=K(D^{1/q})$. Since $D>1$ is $q$-th-power-free, some prime dividing $D$ has exponent nonzero modulo $q$. At any prime of $K$ above it the valuation of $D$ is still nonzero modulo $q$, since the ramification index divides $q-1$. Adjoining $D^{1/q}$ forces a ramification index divisible by $q$ at such a prime, so $[L:K]=q$. The extension $L/\mathbb Q$ is the splitting field of $X^q-D$, and $\operatorname{Gal}(L/K)$ is cyclic of order $q$. Its $q-1$ nonidentity elements form one conjugacy class in $\operatorname{Gal}(L/\mathbb Q)$: conjugation acts on them by the full group $(\mathbb Z/q\mathbb Z)^\times$ acting on $\zeta_q$. This class has density $1/q$. At primes not dividing $qD$ with Frobenius in this class, the action on the roots is a nontrivial translation, so $X^q-D$ has no root modulo the prime.

The absolute discriminant of $L$ is at most $C_q D^{(q-1)^2}$. Indeed the relative discriminant divides the discriminant of the integral power basis over $K$, given up to sign by $q^qD^{q-1}$. Take its norm to $\mathbb Q$ and multiply by $|\operatorname{disc}(K)|^q$. Also every index-two subgroup contains the order-$q$ subgroup. The only quadratic subfield of $L$ is therefore the unique quadratic subfield of the fixed field $K=\mathbb Q(\zeta_q)$. By Stark's theorem for Galois extensions, a possible simple real exceptional zero comes from that quadratic subfield. It is bounded away from one by a constant depending only on $q$. [Stark's theorem as used by Thorner–Zaman, §7](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=30)

Theorem 1.1 of Thorner and Zaman now gives a prime count at least $(1/q-\eta/2)\operatorname{Li}(t)$ in this class for all $t\ge\max(T_{q,\eta},D^{L_{q,\eta}})$, by taking $T_{q,\eta}$ and $L_{q,\eta}$ sufficiently large. In that range the relative error is small because $\ln t/\ln(|\operatorname{disc}(L)|[L:\mathbb Q]^{[L:\mathbb Q]})$ is large and the degree is fixed. The exceptional term is uniformly $o_q(\operatorname{Li}(t))$ by the fixed quadratic subfield. Partial summation converts this to logarithmic prime weight at least $(1/q-\eta)t$, enlarging $T_{q,\eta}$ if necessary. The conversion uses the bound $\pi(u)\ll u/\ln u$ for the integral term, and the weight of any omitted primes dividing $qD$ is at most $\ln(qD)$. [Thorner–Zaman, Theorem 1.1](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=4)

Partially summing the logarithmic prime weight against $1/t$ from $t_0=\max(T_{q,\eta},D^{L_{q,\eta}})$ to $m$, and using $v_p(m!)\ge m/p-1$, gives $\ln c\ge (1/q-\eta)m\ln(m/t_0)-O_{q,\eta}(m)$. If $m<t_0$, the asserted inequality follows from $\ln c\ge0$ with the same $O_{q,\eta}(m)$ allowance. Finally, $\ln c\le M\ln m+O(1)$ when $M<m$. Taking $\eta<\delta$ and then a sufficiently small $\kappa_{q,\delta}$ proves the dichotomy.

When $F$ is itself a $q$-th power, the proposition excludes a non-$q$-th-power prefix with a sufficiently small power-free part, since $\operatorname{pf}_q(c^{q-1})\le\operatorname{pf}_q(c)^{q-1}$. For cubes the gap requirement is $M\le(1/3-\delta)m$. The size restriction applies to the power-free part of the prefix, not to the full prefix value.

For a single-term suffix $n!$, combine the proposition with the unchanged-class bound at $k=q$ and $j=1$. For any fixed $\delta>0$ with
$$
M\le\left(\min\left\{\frac1q,\frac{q^2-3q+1}{(q-1)^2}\right\}-\delta\right)n,
$$
all sufficiently large $n$ require $D>n^\kappa$ for some fixed $\kappa>0$. Indeed, the unchanged class would imply $\ln c\ge((q^2-3q+1)/(q-1)^2)n\ln n-O_q(n)$, contrary to $\ln c\le M\ln n+O(1)$. A nontrivial class below $n^\kappa$ is excluded by the proposition. The coefficient is $1/4$ for $q=3$ and $1/q$ for every odd prime $q\ge5$.

**Combining several odd primes.** Fix a nonempty set $\mathcal Q$ of distinct odd primes. Suppose all $D_q=\operatorname{pf}_q(Fc^{q-1})$ for $q\in\mathcal Q$ exceed one, and put $D_*=\prod_{q\in\mathcal Q}D_q$. The preceding inequality holds with $D_*$ in place of $D$ and with
$$
\rho=1-\prod_{q\in\mathcal Q}(1-1/q)
$$
in place of $1/q$, uniformly in the $D_q$. In particular, if $M\le(\rho-\delta)m$ for fixed $0<\delta<\rho$, then $D_*>m^\kappa$ for some $\kappa=\kappa_{\mathcal Q,\delta}>0$ and all sufficiently large $m$.

Use $K=\mathbb Q(\zeta_{\prod q})$ and the compositum of the splitting fields $K(D_q^{1/q})$. For each $q$, the real field $\mathbb Q(D_q^{1/q})$ has degree $q$ by the valuation argument over $\mathbb Q$. It is nonnormal because the other roots are nonreal, so it cannot be a subfield of the abelian extension $K/\mathbb Q$. Since $K$ contains $\zeta_q$, adjoining the root over $K$ gives a cyclic extension of degree $q$. These extensions have distinct prime degrees, so their compositum has Galois group over $K$ equal to the product of the cyclic groups. The discriminant of the compositum is bounded by a fixed power of $D_*$ times a constant, by applying the same integral power-basis bound at each step of the tower. All quadratic subfields lie in the fixed field $K$, since the kernel of restriction to $K$ has odd order.

For a uniformly chosen group element, the restrictions to the cyclotomic factors at the different $q$ are independent and uniform by CRT. Conditional on these restrictions, the translations of the root sets are also independent and uniform across $q$, because the kernel is the full product. The polynomial at $q$ has no fixed root exactly when the cyclotomic restriction at $q$ is the identity and the translation is nonzero. If the restriction is nonidentity, the action on the $q$ roots is an affine map with nonidentity linear coefficient and has exactly one fixed root. Thus the union of the no-root events is a union of conjugacy classes of density $\rho$. At any of the associated unramified primes, at least one $D_q$ fails the local power test and forces the full factorial valuation into $c$. Applying the same effective Chebotarev estimate to this finite union and summing the prime weights gives the claimed bound. For $\mathcal Q=\{3,5\}$ the coefficient is $\rho=7/15$.

### Combining square and odd-prime power changes

Keep the notation $D_q=\operatorname{pf}_q(Fc^{q-1})$, also for $q=2$, and let $\mathcal Q$ be a fixed nonempty set of odd primes. Suppose $D_2>1$ and $D_q>1$ for every $q\in\mathcal Q$. Define
$$
D_* = D_2\prod_{q\in\mathcal Q}D_q,\qquad
A=\prod_{q\in\mathcal Q}(1-1/q),\qquad
\rho_* =1-\frac{A}{2}\left(1+\frac1{\min\mathcal Q-1}\right).
$$
For each $0<\eta<\rho_*$, there is $C_{\mathcal Q,\eta}>0$ such that
$$
\ln c+C_{\mathcal Q,\eta}m\ln D_*
\ \ge\ (\rho_*-\eta)m\ln m-O_{\mathcal Q,\eta}(m).
$$
Consequently, for a factorial prefix with largest index $M\le(\rho_*-\delta)m$ and fixed $\delta>0$, all such simultaneous changes require $D_*>m^\kappa$ for some $\kappa>0$ and sufficiently large $m$. For $\mathcal Q=\{3,5\}$ this gives $\rho_*=3/5$.

Let $K=\mathbb Q(\zeta_{\prod_{q\in\mathcal Q}q})$, $E=K(\sqrt{D_2})$, and let $L$ be the compositum of $E$ and the splitting fields $K(D_q^{1/q})$. The odd-degree kernel over $E$ is still the full product of the cyclic groups of order $q$: the odd-degree extension over $K$ is linearly disjoint from $E/K$, which has degree at most two. In particular all quadratic subfields of $L$ lie in $E$, and the absolute discriminant of $L$ is bounded by a fixed power of $D_*$ times a fixed constant by the discriminant bound used above.

Write $U=\operatorname{Gal}(K/\mathbb Q)$, with coordinate $u_q\in(\mathbb Z/q\mathbb Z)^\times$, and let $\tau$ be the quadratic character giving the action on $\sqrt{D_2}$. Conditional on $u\in U$ and on $\tau$, the probability that all odd-prime polynomials have fixed roots is
$$
w(u)=\prod_{q\in\mathcal Q}w_q(u_q),\qquad
w_q(1)=1/q,\qquad w_q(u_q)=1\quad(u_q\ne1).
$$
In fact, for $u_q=1$ only the zero translation fixes a root, while for $u_q\ne1$ every affine map has a fixed root. The translations remain uniform and independent in the fiber over $E$. Thus $\mathbb E_U[w]=A$. For every quadratic or trivial character $\chi$ of $U$, let $S$ consist of the coordinates on which it is nontrivial. Orthogonality on each coordinate gives
$$
B_\chi:=\mathbb E_U[\chi w]
=A\prod_{q\in S}\frac{-1}{q-1}.
$$
Here the average on a nontrivial coordinate is $-1/q$, since $w_q$ differs from the constant one only at the identity. In particular $|B_\chi|\le A/(\min\mathcal Q-1)$ for nontrivial $\chi$.

Let $\mathcal B$ be the union of the Frobenius classes for which at least one polynomial, including $X^2-D_2$, has no fixed root. If $\sqrt{D_2}\in K$, then $\tau$ is a nontrivial character of $U$ and
$$
\frac{|\mathcal B|}{|\operatorname{Gal}(L/\mathbb Q)|}
=1-\tfrac12(A+B_\tau)\ \ge\ \rho_*.
$$
All quadratic subfields are then contained in the fixed field $K$, so an exceptional zero is bounded away from one uniformly.

If $\sqrt{D_2}\notin K$, the quadratic sign $\tau$ is independent of $u$, and the density of $\mathcal B$ is $\rho=1-A/2$. A varying quadratic exceptional character must be $\psi=\tau\chi$ for some quadratic or trivial $\chi$ of $U$, since characters inflated from $U$ give fixed quadratic fields. The complement of $\mathcal B$ has $\tau=1$ and conditional probability $w(u)$, so $\mathbb E[\psi\,\mathbf 1_{\mathcal B}]=-B_\chi/2$. The exceptional correction in the Chebotarev main term is therefore $+(B_\chi/2)\operatorname{Li}(t^\beta)$, where $\beta$ is the exceptional zero. For trivial $\chi$ it is favorable. Otherwise it can remove at most $A/(2(\min\mathcal Q-1))$ from the coefficient of $\operatorname{Li}(t)$, since $\operatorname{Li}(t^\beta)\le\operatorname{Li}(t)$ for large $t$. This again leaves at least $\rho_*$. The sign formula follows from Thorner–Zaman's Theorem 1.4 and the restriction of Stark's exceptional quadratic character to a cyclic subgroup containing the given Frobenius element. [Thorner–Zaman, Theorem 1.4](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=6) · [Cho–Lemke Oliver–Zaman, Lemma 5.2 and Theorem 6.1](https://arxiv.org/abs/2510.02309)

The effective Chebotarev error is uniformly small once $t\ge\max(T,D_*^L)$ for suitable constants depending only on $\mathcal Q,\eta$, as in the odd-prime argument. Removing primes dividing $2D_*\prod_{q\in\mathcal Q}q$ costs at most their total logarithmic weight. Each remaining prime in $\mathcal B$ forces $v_p(c)\ge v_p(m!)$ when $p\le m$. Partial summation against $1/t$ and the lower bound $v_p(m!)\ge m/p-1$ therefore give the stated inequality. In the independent case the same proof replaces $\rho_*$ by $\rho$ if there is no exceptional term or its sign is favorable. For $\mathcal Q=\{3,5\}$, that stronger coefficient is $11/15$.

### Fourth-power changes when the prefix grows

Let $D=\operatorname{pf}_4(Fc^3)$, where $\operatorname{pf}_4$ reduces prime exponents modulo four. For any fixed $0<\eta<1/4$, if $D>1$, then
$$
\ln c+C_\eta m\ln D\ \ge\ (1/4-\eta)m\ln m-O_\eta(m)
$$
for a constant $C_\eta$, uniformly in $c,V,D$. If $D$ is nonsquare, the coefficient $1/4-\eta$ can be replaced by $1/2-\eta$.

When $D$ is nonsquare, $\operatorname{sf}(D)=\operatorname{sf}(cF)>1$ and $\operatorname{sf}(D)\le D$, so the squarefree obstruction below proves the stronger bound. Otherwise $D=a^2$ for squarefree $a>1$. For primes $p\equiv1\pmod4$ with $(a/p)=-1$, neither $a$ nor $-a$ is a square modulo $p$. Thus $X^4-D=(X^2-a)(X^2+a)$ has no root modulo $p$. The local argument for the odd-prime power classes applies verbatim with exponent four, giving $v_p(c)\ge v_p(m!)$ at each such $p\le m$.

These primes give a single Frobenius element of the biquadratic field $\mathbb Q(i,\sqrt a)$, of density $1/4$. Its absolute discriminant is bounded by a fixed power of $a$ times a constant, as follows by taking the norm of the discriminant of $X^2-a$ over $\mathbb Q(i)$. The only quadratic character that equals $+1$ on the chosen element is the one associated with $\mathbb Q(i)$, so any exceptional zero with an adverse sign is bounded away from one by a fixed constant. An exceptional zero in either of the other two quadratic characters increases the prime count. Applying effective Chebotarev to this abelian extension gives logarithmically weighted prime count at least $(1/4-\eta)t$ once $t\ge\max(T_\eta,D^{L_\eta})$, as in the preceding arguments. Partial summation and $v_p(m!)\ge m/p-1$ then prove the bound. [Thorner–Zaman, Theorem 1.4](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-p.pdf#page=6)

**Consequences including the unchanged class.** If $M\le(1/4-\delta)m$ and $D\le m^\kappa$ for sufficiently small $\kappa>0$ depending on $\delta>0$, the only possibility for large $m$ is $D=1$. Then the second-order unchanged-class bound applies. In particular, for a single-term suffix $n!$, every fixed $0<B<\ln2-S_4$ gives the following exclusion for all sufficiently large $n$: if $M\le Bn/\ln n$, then $D>n^\kappa$ for some fixed $\kappa>0$. Indeed, the two bounds for $D>1$ rule out $1<D\le n^\kappa$ because $\ln c=O(n)$, while $D=1$ would require $\ln c\ge(\ln2-S_4)n-o(n)$, contradicting $\ln c\le Bn+O(1)$.

If the full sum is a fourth power, then $D=\operatorname{pf}_4(c^3)\le\operatorname{pf}_4(c)^3$, so the last conclusion excludes prefixes with fourth-power-free part at most $n^{\kappa/3}$. More generally, when $4\mid k$, reducing the exponents of $\operatorname{pf}_k(Fc^{k-1})$ modulo four gives $D$. Thus the same lower bound also applies to the $k$-th-power-free part of $Fc^{k-1}$, uniformly in such $k$.

### Squarefree changes when the prefix grows

Write $\operatorname{sf}(a)$ for the squarefree part of a positive integer $a$. Let $c,V>0$, let $m!\mid V$, and set $F=c+V$ and $D=\operatorname{sf}(cF)$. Thus $D=1$ exactly when $c$ and $F$ have the same squarefree part.

**Proposition.** For every fixed $0<\eta<1/2$ there is $L_\eta>0$ such that, if $D>1$ and $q$ is the discriminant of $\mathbb Q(\sqrt D)$, then uniformly in $c,V,D$,
$$
\ln c+\left(\tfrac12-\eta\right)L_\eta m\ln q
\ \ge\ \left(\tfrac12-\eta\right)m\ln m-O_\eta(m).
$$
In particular, for every fixed $0<\delta<1/2$ there is $\kappa_\delta>0$ such that for sufficiently large $m$, a prefix that is a sum of distinct factorials with largest index $M\le(1/2-\delta)m$ can only have $D=1$ or $D>m^{\kappa_\delta}$. The tail can have arbitrary length and largest index. For a square completion $F$, this excludes a nonsquare prefix with squarefree part at most $m^{\kappa_\delta}$.

To see the local constraint, let $p$ be an odd prime at most $m$ with $v_p(c)<v_p(m!)$. Dividing $F=c+V$ by $p^{v_p(c)}$ shows that $v_p(F)=v_p(c)$ and the resulting units for $c$ and $F$ coincide modulo $p$. Thus $p\nmid D$ and $(D/p)=1$. For every odd prime $p\le m$ with $(D/p)=-1$, we therefore have $v_p(c)\ge v_p(m!)$. Hence
$$
\ln c\ge\sum_{\substack{p\le m,\ p\text{ odd}\\(D/p)=-1}}v_p(m!)\ln p.
$$

Write $\chi$ for the primitive quadratic character of conductor $q\le4D$. We claim that for suitable constants $L_\eta,T_\eta$ and every $t\ge\max(T_\eta,q^{L_\eta})$,
$$
\Theta_-(t):=\sum_{\substack{p\le t,\ p\text{ odd}\\\chi(p)=-1}}\ln p
\ \ge\ \left(\tfrac12-\eta\right)t .
$$
Use Thorner and Zaman's Corollary 1.4 with $L_\eta\ge12$. Its relative error can be made at most $\eta$ in every reduced residue class by choosing $L_\eta$ and $T_\eta$ large enough. The main term in each class is $t/\varphi(q)$ times one if there is no exceptional character. If there is one, the multiplier has the form $1-\chi_1(a)B(t,q)$ with $B(t,q)>0$. When $\chi_1=\chi$, the main terms in all classes $\chi(a)=-1$ are increased. When $\chi_1\ne\chi$, its sum over those classes is zero by orthogonality, so the total main term is again $t/2$. Since the error is relative to the nonnegative main term, summing the lower bounds and removing the prime $2$ gives the claim. [Thorner–Zaman, Corollary 1.4 and Remark 1.5](https://arxiv.org/abs/2108.10878)

For $m\ge t_0=\max(T_\eta,q^{L_\eta})$, partial summation on $[t_0,m]$ gives
$$
\sum_{\substack{p\le m,\ p\text{ odd}\\\chi(p)=-1}}\frac{\ln p}{p}
\ \ge\ \left(\tfrac12-\eta\right)\ln(m/t_0)-O(1),
$$
using $\Theta_-(t_0)\le O(t_0)$. Replacing $v_p(m!)$ by the lower bound $m/p-1$ loses $O(m)$ after logarithmic weighting. Since $\ln t_0\le L_\eta\ln q+\ln T_\eta$, this proves the proposition. If $m<t_0$, its right side after moving the $\ln q$ term is at most $O_\eta(m)$, so the same inequality holds. Finally, $\ln c\le \ln(2M!)\le M\ln m+O(1)$ for $M<m$. Take $\eta=\delta/4$ and choose $\kappa_\delta$ sufficiently small that $\eta+(\tfrac12-\eta)L_\eta\kappa_\delta<\delta$. If $1<D\le m^{\kappa_\delta}$, using $q\le4D$ contradicts the bound on $M$ for large $m$.

**Counting polynomially sized changes.** The [linear-prefix class count](#power-classes-with-linearly-growing-prefixes) below gives $O_{B,\delta}(\ln(2X))$ distinct values $D\le m^B$ over the full range $m\le X$ and $M\le(1/2-\delta)m$.

### Squarefree parts of fixed-prefix sums

Fix an integer $c\ge1$ and write $c=d_0s^2$ with $d_0$ squarefree. For a nonempty finite set $T$ of positive indices, put $m=\min T$, $N=\max T$, and $F=c+\sum_{n\in T}n!$. Write $F=dz^2$ with $d$ squarefree and $z>0$.

**Dichotomy.** For every $\epsilon>0$ and all sufficiently large $m$ depending on $c,\epsilon$, either $d=d_0$ or $d=d_0b$, where $b$ is squarefree, all its prime factors exceed $m$, and $b>m^{4\sqrt e-\epsilon}$. In the second case, if $F$ is powerful then $b^3\mid F$.

Indeed, $F\equiv c\pmod{m!}$. For sufficiently large $m$, this fixes $v_p(F)=v_p(c)$ for every $p\mid c$, and $p\nmid F$ for every $p\le m$ with $p\nmid c$. This gives $d=d_0b$ with all prime factors of $b$ exceeding $m$. If $b>1$, then for every odd prime $p\le m$ with $p\nmid c$, the congruence $d_0bz^2\equiv d_0s^2\pmod p$ gives $(b/p)=1$.

Let $D\in\{b,4b\}$ be the fundamental discriminant of $\mathbb Q(\sqrt b)$ and use the nonprincipal character $\chi=(D/\cdot)$ modulo $D$. For any fixed $\eta>0$, Pollack's Theorem 1.1 gives more than $D^{\kappa}$ primes $p\le D^{1/(4\sqrt e)+\eta}$ with $\chi(p)=-1$, for some $\kappa>0$ and all sufficiently large $D$. Since $D\ge b>m$, one of these primes lies outside the fixed set of divisors of $2c$ when $m$ is large. Such a prime exceeds $m$ by the preceding congruence. For $0<\epsilon<4\sqrt e$, choose $\eta$ such that $(4\sqrt e-\epsilon)(1/(4\sqrt e)+\eta)<1$. If $b\le m^{4\sqrt e-\epsilon}$, then $D^{1/(4\sqrt e)+\eta}<m$ for all sufficiently large $m$, a contradiction. For larger $\epsilon$, $b>m$ suffices. In a powerful integer, an odd positive valuation is at least three, so $b^3\mid F$. [Pollack, *Bounds for the first several prime character nonresidues*, Theorem 1.1](https://www.pollack-math.net/hudson.pdf)

**Counting for any fixed multiplier $b$.** Fix $0\le\alpha<\ln2$. For each squarefree $b\ge1$, there are $O_{c,\alpha}((\ln(2X))^3)$ suffixes $T$ with $2\le m\le X$, $N-m\le\alpha m/\ln m$, and $d=d_0b$. The implicit constant is independent of $b$ and the number of terms. For large $m$, $W=\sum_{n\in T}n!$ is divisible by $4c$, and $bz^2=s^2(1+W/c)$. Since $b$ is coprime to $s$, we have $s\mid z$. Thus $u=z/s>0$ is an odd integer satisfying $b u^2=1+W/c$. Distinct suffixes give distinct $u$ for fixed $b$, since $n!>\sum_{1\le j<n}j!$ for $n\ge2$.

Choose $\beta=(\alpha+\ln2)/2$. Consider all such suffixes contained in an integer interval $[M,M+H]$ with $H\le\beta M/\ln M$. Set $A=M!/(2c)$ and $B=(M+H)!/c$, which are integers for large $M$. All $u_i$ in this interval satisfy $b u_i^2\equiv1\pmod{2A}$ and $u_i^2\le1+2B\le3B$. If there is a solution, fix one reference $u_0$. For odd $p\mid A$, comparing $u_i^2$ with $u_0^2$ shows $u_i\equiv\pm u_0\pmod{p^{v_p(A)}}$, since both are units and the prime cannot divide both their sum and their difference. The same two signs work modulo $2^{v_2(A)}$: the smaller of the two valuations of $u_i-u_0$ and $u_i+u_0$ is one, and their product is divisible by $2A$ at $2$. Use the positive sign for the reference itself.

Record the sign $\sigma_i(p)\in\{-1,1\}$ for each prime and multiply an entire row by $-1$ if needed to make its sign at $2$ positive. The products of prime powers on matching and opposite coordinates of two unswapped rows divide $u_i-u_j$ and $u_i+u_j$, respectively. Swapping one row interchanges the products. Both integers have nonzero absolute value at most $4\sqrt B$ and the products multiply to $A$. With $w_p=v_p(A)\ln p$, the weighted inner product of two different rows is bounded above by
$$
\Delta=\ln(B/A)+2\ln4\le(\beta+o(1))M
$$
since $\ln(B/A)\le\ln2+H\ln(M+H)$.

If there are $R$ rows, their weighted sum of squared column totals is at least $w_2R^2$, and expanding it by rows bounds it above by $R\ln A+R(R-1)\Delta$. As $w_2=(\ln2+o(1))M$ by Legendre's formula, we have $w_2-\Delta\gg_\alpha M$. Since $\ln A=O(M\ln M)$, this gives $R=O_{c,\alpha}(\ln M)$. To count minima in $[Y,2Y)$, group them into consecutive integer intervals of length $h=\lfloor(\beta-\alpha)Y/(4\ln(2Y))\rfloor$ starting at $Y$. For each group with left endpoint $M$, the derivative of $u/\ln u$ for $u\ge M>e$ is at most $1/\ln M$. Thus a suffix with minimum $m$ in that group satisfies $N-M\le\alpha M/\ln M+h(1+\alpha/\ln M)\le\beta M/\ln M$ for sufficiently large $Y$. There are $O_\alpha(\ln Y)$ groups, giving $O_{c,\alpha}((\ln Y)^2)$ suffixes in the dyadic block. Summing over dyadic $Y$ proves the bound. Bounded minima $m\ge2$ contribute only finitely many suffixes under the width restriction.

**Wider suffixes for a fixed multiplier.** The same signs give the following bounds, with constants independent of $b$. For fixed $1<\Lambda<2$, the number of suffixes with $m\le X$, $N\le\Lambda m$, and $d=d_0b$ is
$$
\exp\left(O_{c,\Lambda}(X^{\Lambda-1}/\ln X)\right).
$$
In the narrower width range
$$
N-m\le \frac{m}{\ln m}\left(\ln\ln m+\tfrac12\ln\ln\ln m\right)
$$
for $m\ge3$, the count improves to $\exp(O_c(\ln X/\sqrt{\ln\ln X}))$.

To see this, retain the definitions $A=M!/(2c)$, $B=(M+H)!/c$ and the sign rows for an interval $[M,M+H]$, without the earlier restriction on $H$. For $2\le P\le M$, divide the rows into at most $2^{\pi(P)}$ groups according to the signs at primes up to $P$. Within each group, the weight of the shared coordinates is
$$
W_P=\sum_{p\le P}v_p(A)\ln p=M\ln P+O_c(M).
$$
This follows from Legendre's formula with total logarithmically weighted error $O(M)$, and Mertens' first theorem. The signs are defined at every prime up to $P$ when $M$ is large in terms of $c$. Within a group of $R$ rows, the sum of squared column totals, weighted by the prime-power logarithms, is at least $W_PR^2$. The same pairwise bound $\Delta=\ln(B/A)+2\ln4$ therefore gives $(W_P-\Delta)R\le\ln A$. Set
$$
P=K_c\exp\left(H\ln(M+H)/M\right)
$$
with a sufficiently large fixed $K_c$. When $P\le M$, we have $W_P-\Delta\ge M$, because $\ln(B/A)\le\ln2+H\ln(M+H)$. Each group then has $O_c(\ln M)$ rows. [Mertens' first theorem](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)

For $Y\le m<2Y$, group minima into intervals of length $h=\lfloor Y/\ln Y\rfloor$ with left endpoint $M$. Then $m=M+O(M/\ln M)$, and each group can be counted using $H$ equal to the largest allowed $N-M$ in the group. If $N\le\Lambda m$, then
$$
H\ln(M+H)/M\le(\Lambda-1)\ln M+O_\Lambda(1).
$$
Thus $P=O_{c,\Lambda}(M^{\Lambda-1})$, which is less than $M$ for large $M$. The prime-count bound $\pi(P)\ll P/\ln P$ gives $\pi(P)=O_{c,\Lambda}(M^{\Lambda-1}/\ln M)$. In the narrower width range, $m/M=1+O(1/\ln M)$ instead gives
$$
H\ln(M+H)/M\le\ln\ln M+\tfrac12\ln\ln\ln M+O(1).
$$
Consequently $P=O_c(\ln M\sqrt{\ln\ln M})$ and $\pi(P)=O_c(\ln M/\sqrt{\ln\ln M})$. In either width range, the $O(\ln Y)$ groups of minima and the dyadic sum up to $X$ contribute only logarithmic factors, which the displayed exponential bounds absorb. Bounded minima admit only finitely many suffixes under either width condition.

**Counting all polynomially bounded multipliers.** Fix $B_0>0$. The suffixes with $3\le m\le X$ and $b\le m^{B_0}$ use only $O_{c,B_0}(\ln\ln(3X))$ distinct $b$, with no restriction on the width. In the narrow width range $N-m\le\alpha m/\ln m$ for fixed $0\le\alpha<\ln2$, there are $O_{c,B_0,\alpha}((\ln(2X))^3)$ such suffixes. In the width range $N-m\le (m/\ln m)(\ln\ln m+\tfrac12\ln\ln\ln m)$, their number is $\exp(O_{c,B_0}(\ln X/\sqrt{\ln\ln X}))$ as $X\to\infty$.

Fix $A>1$ and let $\mathcal B$ be the set of admissible $b$ for $Y\le m<Y^A$. For large $Y$ they are odd and squarefree, at most $Y^{AB_0}$, and satisfy $(b/p)=1$ at all odd primes $p\le Y$ outside the divisors of $c$. Choose an integer $k>\max(3AB_0,1)$ and put $Z=Y^k$. There are $\gg_{c,k}Z$ odd integers $n\le Z$ coprime to $2c$ whose prime factors are at most $Y$. For this lower bound, form products $a$ of $k$ distinct primes from $(Y^{1-3/(4k)},Y^{1-1/(4k)}]$ and multiply by arbitrary integers up to $Z/a$ coprime to $2c$. The sum of $1/a$ is bounded below in terms of $k$ by partial summation and the prime number theorem. Since $Y^{1/4}\le Z/a\le Y^{3/4}$, each product meets the prime bound, and each has bounded multiplicity because $n\le Z$ and all $k$ selected primes exceed $Y^{1-3/(4k)}$.

Let $\chi_b$ be the quadratic character of the discriminant of $\mathbb Q(\sqrt b)$, or the constant character for $b=1$. On each of the displayed integers $n$ every $\chi_b(n)=1$. For distinct $b,e\in\mathcal B$ the product $\chi_b\chi_e$ has mean zero modulo $4be$. Indeed, at an odd prime dividing exactly one of $b,e$, quadratic reciprocity supplies a nontrivial local Legendre character, and the Chinese remainder theorem separates it from the factors at the other primes and at $2$. Thus its sum up to $Z$ is $O(be)$. Expanding the square gives
$$
Z|\mathcal B|^2\ll_{c,k}\sum_{n\le Z}\left|\sum_{b\in\mathcal B}\chi_b(n)\right|^2
\ll |\mathcal B|Z+|\mathcal B|^2Y^{2AB_0}
\ll_{A,B_0,k}|\mathcal B|Z.
$$
Hence $|\mathcal B|\ll_{c,A,B_0}1$. Taking $A=2$ gives the distinct-class count by covering the minima with consecutive intervals $[Y,Y^2)$. For either width restriction, use the bound on distinct $b$ on each smaller dyadic interval $[Y,2Y)$, multiply by the bound per $b$ proved above for that interval, and sum over the dyadic intervals. For the distinct-class count, even with no width restriction the bounded minima contribute only finitely many classes because $b\le m^{B_0}$.

In particular, for the two prefixes $c=8,144$ of a powerful three-term sum with smallest index at least two, for each fixed $B_0>0$ each prefix has only $O_{B_0}((\ln(2X))^3)$ indices $n\le X$ with $b\le n^{B_0}$, including $b=1$. For large $n$, every powerful value in the nontrivial case still requires $b^3\mid(c+n!)$ and $b^3>n^{12\sqrt e-\epsilon}$ supported on primes exceeding $n$.

### The square factor in a powerful shifted sum

Fix a positive integer $c$ and write $F=c+W$, with $W=\sum_{n\in T}n!$ for a nonempty set of suffix indices having minimum $m\ge2$ and maximum $N$. Suppose $F$ is powerful. For all sufficiently large $m$, the squarefree-part calculation above gives
$$
F/c=b^3u^2
$$
with $b$ positive and squarefree and $u$ a positive integer. Indeed, writing $c=d_0s^2$ and $F=d_0b z^2$ as above, we have $s\mid z$ and $b\mid z$ since each prime of $b$ occurs in $F$ to an odd exponent at least three. Since $\gcd(b,s)=1$, take $u=z/(bs)$. Set $Q=m!/c$. Then $b^3u^2\equiv1\pmod Q$, and every prime at most $m$ divides $Q$ once $m$ is sufficiently large in terms of $c$. Thus both $b,u$ are coprime to these primes, and $u\equiv(b^{-2}u^{-1})^3\pmod Q$.

Write $u=Dv^3$ with $D$ cube-free. We prove that, for tails satisfying
$$
N\le\tfrac32m+m/\ln m,
$$
we have $D>m$ for sufficiently large $m$. For each fixed $B>0$, the tails in this width range with $m\le X$ and $D\le m^B$ use only $O_{c,B}(\ln\ln(3X))$ distinct classes $D$ and number $O_{c,B}((\ln(2X))^2)$. If $N\le\lambda m$ for a fixed $1\le\lambda<3/2$, the number of tails is $O_{c,B,\lambda}(\ln(2X))$. In particular this last bound applies to single factorials. These statements allow $b$ to vary freely and allow arbitrary suffix cardinality.

**Uniform separation for fixed $D$.** Put $t=bv^2$, so that $D^2t^3=1+W/c$. Consider two such tails of minimum at least $M$, for a common fixed $D$. Their values $t_i$ are distinct when the suffix sets differ. For each prime $p\mid M!/c$, both satisfy $D^2t_i^3\equiv1\pmod{p^{v_p(M!/c)}}$. At $p\equiv2\pmod3$, the cube map is injective on units modulo $p$, and once $t_1\equiv t_2\pmod p$ the quotient $(t_1^3-t_2^3)/(t_1-t_2)$ is a unit. Hence the full power of $p$ divides $t_1-t_2$. At $3$, the two roots are congruent modulo $3$ and lifting the exponent gives the same divisibility with a loss of at most one power. The resulting log divisor of $t_1-t_2$ is at least
$$
\tfrac12\ln M! +\tfrac12\left(\tfrac12\ln3-S_3\right)M-o(M)
$$
by the second-order prime-weight calculation for cubes above. Here the fixed factor $c$ costs at most $\ln c$ in prime weight. On the other hand, if both maxima are at most $H$, then $|t_1-t_2|<\max_i t_i\le (1+2H!/c)^{1/3}$. Comparing the logarithms as in the second-order cube bound shows that, for any fixed $\beta<\mu_3$, there is at most one tail of this class with minimum at least $M$ and maximum at most $(3/2)M+\beta M/\ln M$, for large $M$ uniformly in $D$.

Choose $1<\beta<\mu_3$. To count within $Y\le m<2Y$, use intervals of minima starting at $M$ and of length $\lfloor \gamma Y/\ln Y\rfloor$, with fixed $\gamma>0$ sufficiently small in terms of $\beta-1$. Then $m-M\le\gamma M/\ln Y$ and $m/\ln m=(1+o(1))M/\ln M$, so $N\le(3/2)M+\beta M/\ln M$ for large $Y$. There are $O_\beta(\ln Y)$ intervals, and at most one tail per interval for each $D$. For $D=1$, the comparison also works between a positive suffix and the reference value $t=1$ with $W=0$. Using $M=m$ shows that $D=1$ is impossible in the stated width range for large $m$. As $D\mid u$ and every prime factor of $u$ exceeds $m$, it follows that $D>m$.

**Counting polynomially bounded $D$.** Fix $A>1$ and let $\mathcal D$ be the set of distinct admissible $D$ with $Y\le m<Y^A$ and $D\le m^B$. Every such $D$ is cube-free, at most $Y^{AB}$, prime to every rational prime up to $Y$, and a cubic residue at all rational primes $p\le Y$ with $p\equiv1\pmod3$. For fixed integer $k>\max(6AB,1)$, let $\mathcal R$ consist of one primary generator for every ideal of $\mathcal O=\mathbb Z[\omega]$, $\omega=e^{2\pi i/3}$, of norm at most $Y^k$, coprime to $3$ and with every prime ideal factor of norm at most $Y$. Here primary means congruent to $1$ or $-1$ modulo $3$.

We have $|\mathcal R|\gg_k Y^k$. To see this, take products $\mathfrak a$ of $k$ distinct prime ideals, choosing a single ideal above each split rational prime $p\equiv1\pmod3$ in $(Y^{1-3/(4k)},Y^{1-1/(4k)}]$. Their reciprocal norms have sum bounded below by a positive constant depending on $k$. Indeed the sum of reciprocals of the primes in this interval tends to $\frac12\ln((1-1/(4k))/(1-3/(4k)))$ by partial summation, and repeated primes contribute $o(1)$ to its $k$-th power. The norm of $\mathfrak a$ lies between $Y^{k-3/4}$ and $Y^{k-1/4}$. Multiply $\mathfrak a$ by any ideal $\mathfrak b$ prime to $3$ of norm at most $Y^k/\mathrm N\mathfrak a$. This upper bound lies between $Y^{1/4}$ and $Y^{3/4}$, so each resulting ideal is represented in $\mathcal R$. There are $\gg T$ ideals prime to $3$ of norm at most $T$ for large $T$. One can count lattice points $a+b\omega\equiv1\bmod3$ with $|a|,|b|\le\sqrt T/2$ and divide by at most six generators per ideal. Each product ideal has $O_k(1)$ representations as $\mathfrak a\mathfrak b$, since its norm is at most $Y^k$ and each selected prime ideal has norm greater than $Y^{1-3/(4k)}$. Summing $\gg Y^k/\mathrm N\mathfrak a$ choices of $\mathfrak b$ and dividing by this bounded multiplicity proves the lower bound.

For $D\in\mathcal D$ let $\chi_D(\alpha)=(\alpha/D)_3$ be the cubic residue symbol, extended by zero at nonunits modulo $(D)$ and taken to be identically one when $D=1$. For $\alpha\in\mathcal R$, cubic reciprocity gives $\chi_D(\alpha)=(D/\alpha)_3=1$. Indeed each prime ideal factor of $(\alpha)$ lies over a rational prime $p\le Y$. At a split prime $D$ is a cube by the congruence above. At an inert prime $p\equiv2\pmod3$, cubing permutes $\mathbb F_p^\times$, so the rational integer $D$ is already a cube in that subfield of the residue field. The ideals $(D)$ and $(\alpha)$ are coprime and both generators are primary. The composite version of reciprocity follows by multiplicativity from the prime version, since all ideals prime to $3$ have primary generators in $\mathcal O$ and signs do not affect cubic symbols. [Ireland and Rosen, *A Classical Introduction to Modern Number Theory*, Ch. 9](https://gaetan.chenevier.perso.math.cnrs.fr/GT/ireland_rosen.pdf#page=126)

For distinct $D,E\in\mathcal D$, the product $\chi_D\overline{\chi_E}$ has mean zero on $\mathcal O/(DE)$. In fact, some rational prime has different exponents in $D$ and $E$ modulo $3$. At any Eisenstein prime above it, the exponents still differ modulo $3$ because the rational prime is unramified. The local cubic residue character on its residue field is surjective onto the cube roots of unity. The product character on the unit group of $\mathcal O/(DE)$ is therefore nonprincipal by the Chinese remainder theorem, and it is zero off that unit group. This applies also when $D$ and $E$ have the same prime support.

Put $L=\lceil 2Y^{k/2}\rceil$ and sum over the integer coordinate box $-L\le a,b\le L$, which contains every generator in $\mathcal R$. For a pair of distinct $D,E$, partition each coordinate into consecutive segments of length $DE$, with a possible shorter segment at the end. Each full square of side $DE$ runs through all residue classes modulo $(DE)$, so its contribution is zero. The remaining pairs of coordinates number $O(L\,DE)$, since $DE\le Y^{2AB}<L$ for large $Y$. Each diagonal sum is $O(L^2)$. Expanding the square thus gives
$$
|\mathcal R||\mathcal D|^2
\le \sum_{|a|,|b|\le L}\left|\sum_{D\in\mathcal D}\chi_D(a+b\omega)\right|^2
\ll |\mathcal D|L^2+|\mathcal D|^2 LY^{2AB}
\ll_{A,B,k}|\mathcal D|Y^k.
$$
The last inequality uses $|\mathcal D|\le Y^{AB}$ and $k>6AB$. Thus $|\mathcal D|\ll_{A,B}1$. Take $A=2$. Covering the minima up to $X$ by $O(\ln\ln(3X))$ consecutive intervals $[Y,Y^2)$ gives the bound on the number of distinct classes. For the tail count, each dyadic interval $[Y,2Y)$ is contained in $[Y,Y^2)$ for $Y\ge2$, so it has $O_B(1)$ classes. The separation estimate above gives $O_\beta(\ln Y)$ tails per class in each dyadic interval. If $N\le\lambda m$ with $\lambda<3/2$, choose a fixed $\theta>0$ with $\lambda(1+\theta)<3/2$. Subdivide a dyadic interval into $O_\lambda(1)$ intervals $[M,(1+\theta)M)$ (rounding endpoints to integers). The same separation estimate gives one tail per class in each such interval. Summing dyadically proves both tail counts. The bounded minima $m\ge2$ contribute only finitely many tails under the width condition.

**Extension to arbitrary shifted sums.** Even when $F$ is not powerful, for large $m$ write $F/c=R t^3$ with $R=\operatorname{pf}_3(F/c)$. Since $Rt^3\equiv1\bmod(m!/c)$, the class $R$ is coprime to every prime up to $m$ and is a cube modulo each of them. The character argument therefore gives $O_{A,B}(1)$ such classes $R\le m^B$ on $Y\le m<Y^A$ at any suffix width. Taking $A=2$ gives $O_{c,B}(\ln\ln(3X))$ distinct classes for $m\le X$. The separation argument also applies with $R$ in place of $D^2$, because it only uses that the coefficient of $t^3$ is fixed, positive and a unit at the selected primes. Thus the same two suffix counts hold with $R\le m^B$ in place of $D\le m^B$. In the width range $N\le(3/2)m+m/\ln m$, the comparison with $t=1$ excludes $R=1$ for large $m$, so $R>m$. For a powerful $F$ these classes are related by $R=\operatorname{pf}_3(D^2)$.

**Class counts for sublinear growing prefixes.** Fix $0<\rho<1$ and $B>0$. For factorial prefixes with largest index at most $m^{1-\rho}$, each of the classes $\operatorname{sf}(Fc)$ and $\operatorname{pf}_3(Fc^2)$ takes only $O_{\rho,B}(\ln\ln(3X))$ distinct values at most $m^B$ as $m\le X$. There is no restriction on the suffix width or on the number of terms in either part.

In a block $Y\le m<Y^A$ take $A=(1-\rho/2)/(1-\rho)>1$. The prefix bound gives $\ln c=O_\rho(Y^{1-\rho/2}\ln Y)$. For every prime $p\le U=Y^{\rho/4}$, we have $v_p(m!)\ln p\ge\lfloor Y/U\rfloor\ln2>\ln c$ when $Y$ is large. Write $e=v_p(c)$. Then $F/p^e\equiv c/p^e\not\equiv0\bmod p$. Consequently for $q=2,3$ the class $R_q=\operatorname{pf}_q(Fc^{q-1})$ is prime to $p$ and is a $q$-th power modulo $p$: if $Fc^{q-1}=R_q s^q$, divide by $p^{qe}$ to get $R_q(s/p^e)^q\equiv(c/p^e)^q\bmod p$. In particular $R_2=\operatorname{sf}(Fc)$ is odd. The quadratic and cubic class counts just proved apply with smoothness bound $U$ and class bound $m^B\le U^{4AB/\rho}$. They give $O_{\rho,B}(1)$ distinct classes per block, even when the prefixes vary within the block. Covering the minima by consecutive intervals $[Y,Y^A)$ finishes the count. Bounded minima give only finitely many classes under the size restriction.

### Power classes with linearly growing prefixes

Fix $B,\delta>0$. Put $D=\operatorname{sf}(Fc)$ and $R=\operatorname{pf}_3(Fc^2)$, where $M$ is the largest prefix index and $m$ is the least suffix index. For all $m\le X$ the following hold.

1. If $M\le(1/2-\delta)m$, there are $O_{B,\delta}(\ln(2X))$ distinct classes $D\le m^B$.
2. If $M\le(1/3-\delta)m$, there are $O_{B,\delta}(\ln(2X))$ distinct classes $R\le m^B$.
3. If $M\le(2/3-\delta)m$ and both $D,R\le m^B$, there are sets of square classes, cubic classes and ordered pairs, each of size $O_{B,\delta}(\ln(2X))$, such that every admissible $(D,R)$ belongs to one of these sets through its corresponding coordinate or pair.

There is no condition on the suffix width or the number of terms. The sets can contain the class $1$.

**Prime character sums.** Fix $\tau>0$, $C>0$ and a fixed set of primes $\mathcal P\subset(Y^\tau,Y]$. In the cubic case require $p\equiv1\pmod3$ and choose one generator $\pi_p\equiv1\bmod3$ of a prime ideal above $p$ for each $p\in\mathcal P$. Consider either of the following character families, with parameters bounded by $Y^C$:

- Quadratic Dirichlet characters $\chi_D$ attached to positive squarefree $D$, evaluated at $p$.
- Characters $\chi_D(\mathrm N\alpha)(\alpha/R_0)_3$ on $\mathbb Z[\omega]$, with $D$ positive squarefree and $R_0$ positive cube-free and prime to $3$, evaluated at $\alpha=\pi_p$. Taking $D=1$ leaves the cubic family alone.

In either family denote the evaluation point by $x_p$. For any fixed complex numbers $|\eta_p|\le1$ independent of the row, at most $O_{C,\tau,\nu}(\ln(2Y))$ rows satisfy
$$
\left|\sum_{p\in\mathcal P}\eta_p\psi(x_p)\frac{\ln p}{p\ln Y}\right|\ge\nu
$$
for a fixed $\nu>0$. The quadratic character for $D=1$ and the cubic character for $R_0=1$ are trivial.

To distinguish the mixed rows, first restrict their quotient to units modulo a common integer modulus. Its quadratic and cubic factors have coprime orders. Distinct cube-free $R_0$ give distinct cubic factors by the local argument above. For the quadratic factors, write $d=\operatorname{sf}(DE)$ for two distinct squarefree parameters. On units the quotient equals $\chi_d(\mathrm N\alpha)$. If $d$ has a prime divisor $p>3$, the norm on the units of $\mathcal O/(p)$ maps onto $\mathbb F_p^\times$, by the finite field norm in the inert case and by the product map in the split case. Choosing a local norm with Legendre symbol $-1$ and setting the other local components equal to $1$ proves nontriviality. Otherwise $d$ is one of $2,3,6$. The elements $3+\omega$ and $4+\omega$ have norms $7$ and $13$, respectively, and $\chi_d$ is negative on at least one of these two norms for each such $d$. Prescribe the corresponding element modulo $24$ and impose $\alpha\equiv1$ at every rational prime $p>3$ dividing either row modulus. The Chinese remainder theorem proves nontriviality in this case too. In the rational family the quadratic characters are distinct by their fundamental discriminants. Thus the product of one row and the conjugate of a distinct row has mean zero modulo a common rational integer $q\le16Y^{4C}$ in both families, since each mixed row has period dividing $4DR_0$.

For the stated bound on biased rows, set $w_p=\ln p/(p\ln Y)$ and choose an integer $k$ with $k\tau/2>4C+1$. The total weight $\sum w_p$ is $O(1)$ and $\max w_p\le Y^{-\tau}$. Expanding the $k$-th power of the prime sum, repeated primes contribute $O_k(Y^{-\tau})$ and each distinct-prime product occurs $k!$ times. For each biased row the sum over products $x=\prod_{p\in S}x_p$ of $k$ distinct primes, with coefficients $a_x=\prod_{p\in S}(\eta_p w_p)$, therefore has modulus bounded below by a positive constant depending on $k,\nu$. In the Eisenstein case the selected prime ideals determine the product uniquely, and the product of the chosen generators is the unique generator congruent to $1\bmod3$. In both cases $\sum_x|a_x|=O_k(1)$, and $|a_x|\le 1/n(x)$, where $n(x)=x$ in the rational case and $n(x)=\mathrm N x$ in the Eisenstein case.

Let the height $h(x)$ be $|x|$ on $\mathbb Z$ and $\max(|a|,|b|)$ for $x=a+b\omega$ on $\mathcal O$. Write $l=1$ for $\mathbb Z$ and $l=2$ for $\mathcal O$. On the products, $n(x)\asymp h(x)^l$, so their heights lie in an annulus $L\le h(x)\le H$ with $L\asymp Y^{k\tau/l}$ and $H\asymp Y^{k/l}$. The sum of $h(x)^{-l}$ over this annulus in the entire lattice is $O_k(\ln(2Y))$. For different rows the corresponding weighted inner product is $O(q/L)$. Indeed, in a box $h(x)\le t$ the sum over each full coordinate block of side $q$ vanishes, and at most $O_l(qt^{l-1})$ points remain when $t\ge L>q$. Partial summation, with weight $t^{-l}$, gives the inner-product bound including both endpoints. Take phases $\lambda_\psi$ of modulus one so that all the amplified row values have the same argument. Cauchy–Schwarz with weight $h(x)^{-l}$ bounds the square of their total by
$$
\left(\sum_x |a_x|^2 h(x)^l\right)
\left(\sum_{L\le h(x)\le H} h(x)^{-l}
\left|\sum_\psi\lambda_\psi\psi(x)\right|^2\right).
$$
The first factor is $O_k(1)$. If the number of rows is $J$, the second is $O_k(J\ln(2Y))+O(J^2Y^{4C}/L)$. The left side is $\gg_{k,\nu}J^2$, so the off-diagonal term can be absorbed for large $Y$. This proves the prime-sum bound.

**Application to the prefix.** Omit the primes dividing $6DR$. For polynomially bounded $D,R$, their weight $\sum_{p\mid6DR}\ln p/p$ is $O_B(\ln\ln m)$, splitting the sum at $\ln m$ and using $\ln(6DR)=O_B(\ln m)$. At the remaining primes put $a=\chi_D(p)$. For $p\equiv1\bmod3$ put $z=(R/\pi_p)_3$ and $x=\Re z$. The indicators for a square residue and for a cubic residue are $(1+a)/2$ and $(1+2x)/3$ on split primes. Cubing is bijective at inert primes, so the cubic indicator is one there. By the local valuation constraint, failure of either required residue condition costs the full weight $v_p(m!)\ln p$ in $\ln c$. Thus the sum of $\ln p/p$ over primes that pass the required tests is at least $\ln m-(\ln c)/m-O_B(\ln\ln m)$, using $v_p(m!)\ge m/p-1$. Here $\ln c\le M\ln m+O(1)$.

For only the square test the principal contribution is $(1/2)\ln m+O_B(\ln\ln m)$. For only the cube test it is $(2/3)\ln m+o_B(\ln m)$ by the prime number theorem in progressions. In these two cases the excess is supplied by $a$, or by $x$ on the split primes, respectively. For both tests the indicator is $(1+a)/2$ on inert primes and $(1+a+2x+2ax)/6$ on split primes. Its constant contribution is $(1/3)\ln m+o_B(\ln m)$. Under the third hypothesis, at least one of the sums with summands $a$ on inert primes, $a$ on split primes, $x$ on split primes, or $ax$ on split primes, weighted by $\ln p/p$, must therefore be positive and $\gg_\delta\ln m$. The analogous positive bias holds in the first two cases with their respective thresholds.

Take $\tau=\min(\delta/16,1/16)$ and $A=1+\tau$. In $Y\le m<Y^A$, removing $p\le Y^\tau$ and $p>Y$ costs at most $2\tau\ln Y+O(1)$ in each sum. More precisely, the coefficient-weighted total in the relevant indicator expansion loses at most $2\tau\ln Y+O(1)$, since at each prime the sum of absolute coefficients of the nonconstant terms is at most one. Reinstating omitted primes in the character sums costs $O_B(\ln\ln Y)$. Thus some sum over the common range $(Y^\tau,Y]$ still has a positive bias of size $\gg_\delta\ln Y$.

For the cubic and mixed sums, write $R=3^jR_0$ for $j\in\{0,1,2\}$. Fix $j$ and include the factor $(3/\pi_p)_3^j$ in $\eta_p$. On primes away from $6DR$, cubic reciprocity gives $z=\eta_p(\pi_p/R_0)_3$, and $\mathrm N\pi_p=p$ accounts for the additional factor $a$ in a mixed row. All row parameters are at most $Y^{AB}$. The prime-sum bound gives $O_{B,\delta}(\ln(2Y))$ square classes, cubic classes or mixed pairs, as required by the three alternatives. In the cases of a single test only its parameters and its ramified primes are used. Finally, consecutive blocks $[Y,Y^A)$ up to $X$ have geometrically increasing $\ln Y$, so their bounds sum to $O_{B,\delta}(\ln(2X))$. Bounded minima contribute only finitely many classes under the polynomial bound.

---

## Theorem 3: Quantitative General-$r$ Effective Bounds (Strengthening Brindza–Erdős 1991)

Brindza and Erdős proved that the smallest index in a powerful sum is bounded for each fixed number of terms. The following argument uses the valuation-one locking lemmas in [`GeneralREffective.lean`](../lean/Erdos1108Certs/GeneralREffective.lean). A prime-weight lower bound at one starting point suffices for the whole induction.

### Prime locking from one starting point

Let $m=n_1$ and $x=\lfloor m/2\rfloor$. Suppose that for some fixed $a>0$ and integer $h_0\ge\ln(2m)$ we have
$$
\vartheta(x+H)-\vartheta(x)\ge aH
\qquad(h_0\le H\le \lfloor m/8\rfloor,\ H\in\mathbb N).
\tag{A}
$$
There is a constant $\Lambda>1$ depending only on $a$ such that a powerful sum with $r$ terms must satisfy, for sufficiently large $m$,
$$
h_0\bigl(\Lambda\ln(2m)\bigr)^{r-1}>\frac{m}{(\ln(2m))^2}.
\tag{B}
$$

For the proof, suppose the opposite inequality holds and set $U_j=h_0(\Lambda\ln(2m))^{j-1}$. In this range $r\le m$ for sufficiently large $m$. We induct on $D_j=n_j-m\le U_j$, starting with $D_1=0$. The prefix cofactor $A_j=(\sum_{i\le j}n_i!)/m!$ has
$$
\ln A_j\le D_j\ln(2m)+\ln j.
$$
Also $\vartheta(n_j/2)-\vartheta(x)\le(D_j+2)\ln(2m)$ by counting all integers in the interval. Put
$$
H_j=h_0+\left\lceil a^{-1}\bigl((2D_j+2)\ln(2m)+\ln j+1\bigr)\right\rceil.
$$
By the induction bound, $H_j\ll_a m/\ln m<m/8$ for large $m$. Applying (A) and subtracting the preceding trivial estimate gives
$$
\vartheta(x+H_j)-\vartheta(n_j/2)>\ln A_j.
$$
Thus there exists a prime $p\in(n_j/2,x+H_j]\subset(n_j/2,m]$ that does not divide $A_j$. If all those primes divided $A_j$, their product would divide it and contradict the strict logarithmic inequality.

For $j<r$, the local locking lemma gives $n_{j+1}<2p$, hence $D_{j+1}\le2H_j\le\Lambda\ln(2m)\,U_j=U_{j+1}$. The last inequality holds for a fixed sufficiently large $\Lambda$ because $U_j\ge h_0\ge\ln(2m)$ and $\ln j\le\ln m$. At $j=r$, the same prime has valuation one in $m!A_r=F(S)$ since $p\le m\le n_r<2p$, contradicting powerfulness. This proves (B).

The final locking step also gives a restriction on the total span without a bound on $r$. Every powerful sum with $m\to\infty$ satisfies $n_r-m\ge(1/2-o(1))m/\ln m$. In fact, if $D=n_r-m=O(m/\ln m)$, every prime in $(n_r/2,m]$ must divide $A_r$. The ordinary prime number theorem gives $\vartheta(m)-\vartheta(n_r/2)=(1/2-o(1))m$, while $\ln A_r\le D\ln n_r+\ln(D+1)$ since $r\le D+1$. Comparing gives the claimed bound. It holds automatically for larger spans.

### Logarithmically many summands for every perfect power

There is an absolute $c_0>0$ such that, for all sufficiently large $m$, if $F(S)=y^k$ with $k\ge2$ and $\min S=m$, then for every integer $H\in[m^{3/4},m^{7/8}]$ the set $S$ meets
$$
[m+c_0H,m+H).
$$
Consequently $|S|\gg\ln m$, with an absolute implicit constant independent of $k$. Equivalently, $m\le\exp(O(|S|))$ for perfect powers. There is no assumption on the largest index.

To prove the interval assertion, write $P=\sum_{n\in S,\,n<m+H}n!$ and let $d$ be the largest offset $n-m$ occurring in $P$. The omitted terms are all divisible by $(m+H)!$. The normalized prefix $P/m!$ is a positive integer, and
$$
\ln(P/m!)\le d\ln(m+H)+\ln(H+1).
$$
Let $L=\lfloor m^{1/16}\rfloor$. For each integer $2\le j\le L$ use the primes in $(m/j,(m+H)/j]$. These intervals are disjoint: $(j-1)H<m$ implies $(m+H)/j<m/(j-1)$. Also every such prime lies above $\sqrt{m+H}$. For these primes Legendre's formula gives
$$
v_p(m!)=j-1,\qquad v_p((m+H)!)=j.
$$
Indeed $j-1<m/p<j$ and $j\le (m+H)/p<j+1$, since $jH/m<1$ for large $m$. Whenever $k\nmid j-1$, the valuation of $F(S)$ is a multiple of $k$ greater than $j-1$, because $m!\mid F(S)$. Thus $p^j$ divides $F(S)$ and the omitted terms, so $p\mid P/m!$.

The forward Chebyshev increment of Baker–Harman–Pintz used below applies throughout these prime intervals. Their lengths are $H/j\ge m^{11/16}$ and their endpoints are at most $m+H$. Starting at $m/j$ and concatenating intervals of length $x^{21/40}$ from each current left endpoint $x$, the unused portion has length $O(m^{21/40})=o(H/j)$ uniformly in $H,j$. Hence the logarithmic prime weight in $(m/j,(m+H)/j]$ is at least $0.04H/j$ for sufficiently large $m$. The sum of $1/j$ over $2\le j\le L$ with $k\mid j-1$ is at most $\frac1k\sum_{h\le L}1/h$. Therefore
$$
\ln(P/m!)\ge 0.04H
\sum_{\substack{2\le j\le L\\k\nmid j-1}}\frac1j
\ge 0.04H\bigl(\tfrac12\ln L-O(1)\bigr).
$$
Comparing the two bounds gives $d\ge c_0H$, for instance with $c_0=1/5000$ and $m$ sufficiently large. All constants are uniform over integers $k\ge2$. Choosing integer $H$ from a geometric sequence of ratio $2/c_0$ in the stated range produces $\gg\ln m$ disjoint required intervals, even after rounding $H$ up. [Baker–Harman–Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

### Counting initial supports that can extend to powerful numbers

For each $m$, consider all subsets $U$ of $\{m,\ldots,2m\}$ with $m\in U$. Call $U$ extendible to a powerful number if some finite $S$ with $S\cap[m,2m]=U$ and $\min S=m$ has powerful sum $F(S)$. Then the number of extendible $U$ is at most
$$
2^{\,m-(1/2-o(1))m/\ln\ln m}.
$$
For extendibility to a perfect power of any exponent $k\ge2$, even allowing the exponent to depend on $U$ and its extension, the bound improves to
$$
2^{\,m-(\ln2-o(1))m/\ln\ln m}.
$$
These bounds impose no restriction on the indices above $2m$.

**A congruence determines a block of choices.** Put $\ell=\lfloor\ln m/\ln\ln m\rfloor$. Suppose $t=jp$ for a prime $p$ with $p^2>2m$, $p>\ell$, $m+\ell<t\le2m$ and $(j-1)p\le m$. Then $v_p(m!)=j-1$. If an extension satisfies $p^j\mid F(S)$, the choice of indices in the block $[t-\ell,t-2]$ is uniquely determined by the choices at all other indices up to $t-1$, whenever a choice in that block exists. In fact, the terms of index at least $t$ vanish modulo $p^j$. Divide the congruence for the remaining terms by $p^{j-1}$, and divide modulo $p$ by the unit $(t-\ell)!/p^{j-1}$. The block weights for indices $t-\ell+d$ with $0\le d\le\ell-2$ then become
$$
(-1)^d\frac{(\ell-1)!}{(\ell-1-d)!}\pmod p.
$$
The absolute values of these integer representatives grow by factors at least $2$. Therefore their signed subset sums are distinct over the integers, by comparing the largest weight on which two subsets differ. Any two such sums differ by at most the total of the absolute values, which is less than $2(\ell-1)!$. For $p\ge m/J$ with fixed $J$ and sufficiently large $m$ this total is less than $p$, by Stirling's formula. Thus the subset sums are distinct modulo $p$. The index $t-1$ is kept outside the block because the last two factorial weights before $t$ have equal magnitudes modulo $p$.

If the cutoffs $t$ are separated by at least $\ell$, their blocks are disjoint and lie in $(m,2m)$. Fixing all choices outside these blocks leaves at most one extendible $U$. Process the cutoffs in order: each congruence depends only on indices before its own cutoff, so the earlier blocks are already determined and no later block occurs. Consequently $K$ such cutoffs with required divisibility give at most $2^{m-K(\ell-1)}$ possible $U$.

**Selecting separated cutoffs.** Fix an integer $J\ge2$. For each $2\le j\le J$ take primes in $m/j<p\le m/(j-1)$ and cutoffs $t=jp$. Discard $t\le m+\ell$. The prime number theorem gives $(1/(j(j-1))+o_J(1))m/\ln m$ cutoffs for each $j$. Distinct prime choices give distinct cutoffs, since two different primes above $m/J$ cannot both divide an integer at most $2m$ for large $m$. Removing all cutoffs that belong to a pair of distinct cutoffs at distance less than $\ell$ discards only $o_J(m/\ln m)$ of them.

For the last assertion, fix $i,j\le J$ and $1\le h<\ell$, and count pairs $t=ip$, $t+h=jq$ with $p,q$ prime and $m<t\le2m$. If $g=\gcd(i,j)$ does not divide $h$ there are no pairs. Otherwise $t$ lies in a residue class modulo $l=\operatorname{lcm}(i,j)$, so writing $t=t_0+ls$ expresses $p$ and $q$ as two integral linear forms in $s$, with leading coefficients $l/i,l/j$ and determinant $h/g$. The uniform upper-bound sieve for two linear forms gives
$$
\#\{(p,q)\}\ll_J \frac{m}{(\ln m)^2}\prod_{r\mid h,\ r\text{ prime}}\left(1+\frac{C}{r}\right)
$$
with an absolute $C$. Its factors at primes dividing $ij$ are absorbed into the constant depending on $J$, and the interval for $s$ has length $O(m)$ and can be enlarged to length $\asymp m$. Summed over $h<\ell$, the product is $O(\ell)$, by expansion over squarefree divisors and the convergent product $\prod_r(1+C/r^2)$. Thus there are $O_J(m\ell/(\ln m)^2)=o_J(m/\ln m)$ close pairs. [Ding, Li and Li, Lemma 2.2, a uniform Selberg upper-bound sieve for two linear forms](https://arxiv.org/pdf/2607.03662#page=3)

For powerful sums use $j=2$, where $p\mid m!$ and powerfulness forces $p^2\mid F(S)$. There are $(1/2-o(1))m/\ln m$ separated cutoffs. For $k$-th powers use all $j\le J$ with $k\nmid j-1$, since $F(S)$ is divisible by $m!$ and $v_p(F(S))$ is a multiple of $k$. In this case $p^j\mid F(S)$. The available coefficient in $K$ is at least
$$
\sum_{\substack{2\le j\le J\\ k\nmid j-1}}\frac1{j(j-1)}
\ \ge\ \ln2-\frac1J.
$$
Indeed the omitted infinite sum over $j-1=kh$ is at most the sum over $j-1=2h$, namely $1-\ln2$. For a fixed $J$, exponents $k\ge J$ all use the same set of layers, so taking the union over exponents costs only a factor of at most $J$. The estimate for arbitrary exponents follows by taking $J$ arbitrarily large and then $m$ sufficiently large for that $J$.

**Excluded minima near a prime multiple.** The same signed weights give an exact local exclusion. Suppose $m=t-d\ge1$ with $t=jp$, $p$ prime, $1\le d<p$, $d\ne2$ and $2(d-1)!<p$. Then every factorial sum starting at $m$ satisfies $v_p(F(S))=v_p(m!)$. In fact, the terms below $t$ have common valuation $v_p(m!)$ and the terms at or above $t$ have strictly larger valuation. After dividing by $m!$ the terms below $t$ have weights $(-1)^i(d-1)!/(d-1-i)!\bmod p$, for $0\le i\le d-1$. If $d=1$, the coefficient at the required index $m$ is one. If $d\ge3$, the last two weights have equal magnitude $(d-1)!$ and opposite signs. Their sum, for any selection, is zero or has magnitude $(d-1)!$. The earlier weights have total absolute value less than $(d-1)!$, and their signed sum is nonzero because $m$ is selected and these earlier weights are superincreasing in absolute value. Hence the full signed sum is nonzero and has magnitude less than $2(d-1)!<p$. The asserted valuation follows. This argument does not require $t<p^2$.

In particular, for $t=2p$ every such minimum $2p-d$ is excluded for powerful sums of arbitrary cardinality. The number of excluded minima up to $X$ obtained in this way is at least
$$
\bigl(\tfrac12-o(1)\bigr)\frac{X}{\ln\ln X}.
$$
To see this, use primes $X/\ln X<p\le X/2$ and all $1\le d\le\lfloor\ln X/\ln\ln X\rfloor$ except $2$. For large $X$ all of these offsets satisfy $d<p$ and $2(d-1)!<X/\ln X$. As in the separation argument above, discard primes in pairs at distance less than $\lfloor\ln X/\ln\ln X\rfloor$, losing only $o(X/\ln X)$ primes. The remaining offset intervals are disjoint. Each contains $\lfloor\ln X/\ln\ln X\rfloor-1$ excluded minima and the number of remaining primes is $(1/2-o(1))X/\ln X$.

### Positive lower density of minima excluded for all powerful sums

**Update.** [Prefix lists](PREFIX_LIST.md) improves both conclusions. For the support estimate here, the cited cumulative bound alone does not establish its dyadic analogue. We now use the separate dyadic argument with $B=3.5$ in that note throughout the support proof. The minima calculation still uses $B=3.454$.

The minima at which **every** factorial sum fails to be powerful have lower natural density at least
$$
\frac{1}{2\ln2+3.454}>0.206 \qquad (\approx 0.2066).
$$
There is also a uniform support bound. For every large $m$, among the $2^m$ subsets of $[m,2m]$ containing $m$, at most
$$
2^{(1-\sigma+o(1))m},\qquad \sigma=\frac1{2\ln3+3.5}>0.175,
$$
can extend to a powerful sum, with arbitrary indices above $2m$.

**Prime-pair input.** Let $\mathfrak S_{\mathrm{HL}}(2h) = 2 C_2 \prod_{p\mid h,\, p>2}\frac{p-1}{p-2}$ (with $C_2 = \prod_{p>2}(1-(p-1)^{-2})$) denote the Hardy–Littlewood singular series for prime pairs of even difference $2h$. For primes $p,p+2h\le Y$ with $p>Y/(\ln Y)^4$, the Fouvry–Grupp upper-bound sieve (cited in Bazzanella–Languasco–Zaccagnini, Lemma 2) gives a pair count of at most $(B+o(1))\mathfrak S_{\mathrm{HL}}(2h)Y/(\ln Y)^2$ uniformly for $1\le h=O(\ln Y)$, where $B=3.454$. For both primes in $(Y/2,Y]$, we use $B=3.5$ with $Y/2$ in the numerator by [Section 1 of the later proof](PREFIX_LIST.md#1-prime-pair-inputs). In Bazzanella–Languasco–Zaccagnini, Lemma 3 gives $\sum_{n\le T}\mathfrak S(n)\sim T$ summing over all integers $n\le T$ (with $\mathfrak S(n)=0$ for odd $n$), so summing over even shifts $n=2h$ gives $\sum_{1\le h\le T}\mathfrak S_{\mathrm{HL}}(2h)=\sum_{n\le 2T}\mathfrak S(n)\sim 2T$. By partial summation, as $D\to\infty$,
$$
\sum_{h\ge1}(D-4h)_+\mathfrak S_{\mathrm{HL}}(2h)\sim \frac{D^2}{4},
$$
where $(u)_+=\max(u,0)$ and the factor $4$ is the distance between the cutoffs $2p$ and $2(p+2h)$. [Bazzanella, Languasco and Zaccagnini, *Prime numbers in logarithmic intervals*, Lemmas 2 and 3](https://www.ams.org/tran/2010-362-05/S0002-9947-09-05009-0/S0002-9947-09-05009-0.pdf)

**Exclusion at logarithmic offsets.** Fix $0<a<1/\ln2$, put $D=\lfloor a\ln X\rfloor$, and take $X/(2(\ln(X/2))^4)<p\le X/2$. For $m=2p-d$ with $1\le d\le D$ and $d\ne2$, the proof of the local exclusion above uses nonzero signed sums of the factorial weights. As integers, these sums depend only on $d$ and the selected offsets, and have magnitude at most $2(d-1)!$. There are at most $2^{d-1}$ sums for each $d$, since $m$ is selected. A nonzero integer of this size has $O(D\ln(2D)/\ln X)$ prime divisors in the given prime range. Thus all offsets $1\le d\le D$, $d\ne2$, work simultaneously except for
$$
O\left(2^D D\ln(2D)/\ln X\right)=o(X/\ln X)
$$
primes. For every retained prime, the same signed sum is nonzero modulo $p$ by the removal of these divisors. Hence every factorial sum starting at any such $m$ has $p$-adic valuation one.

Let $Z_m$ count the retained primes covering $m$, that is, those with $1\le 2p-m\le D$ and $2p-m\ne2$. The prime number theorem gives $\sum_{m\le X}Z_m=(a/2+o(1))X$. The intersection associated with a pair of primes of difference $2h$ has at most $(D-4h)_+$ indices. Counting ordered pairs $(p,q)$ ($p\ne q$) via the prime-pair input with $Y=X/2$ and $\sum_{h\ge1}(D-4h)_+\mathfrak S_{\mathrm{HL}}(2h)\sim D^2/4$ yields
$$
\sum_{m\le X}Z_m^2\le \left(\frac{a}{2} + 2\cdot\frac{B}{2}\cdot\frac{a^2}{4} + o(1)\right)X = \left(\frac{a}{2}+\frac{Ba^2}{4}+o(1)\right)X.
$$
Cauchy–Schwarz gives lower density at least $\frac{(a/2)^2}{a/2+Ba^2/4} = \frac{a}{2+Ba}$ for the set with $Z_m>0$. Letting $a$ increase to $1/\ln2$ proves the stated constant $\frac{1}{2\ln2+3.454}>0.206$.

**Exponential bound on the number of supports.** Fix $0<b<1/\ln3$ and take $\ell=\lfloor b\ln m\rfloor$. Use primes $p\in(m/2,m]$ with $2p-\ell>m$. Consider the signed weights for the block $[2p-\ell,2p-2]$ above. Differences of subset sums are nonzero integers for distinct subsets, by the growth of the absolute weights. There are at most $3^{\ell-1}$ possible differences and their magnitudes are at most $2(\ell-1)!$. The same divisor count shows that, except for $o(m/\ln m)$ primes, these differences are all nonzero modulo $p$. Thus the reconstruction argument applies at each retained prime, and also applies to every subset of its block.

Let $U$ be the union of the intervals $[2p-\ell,2p-1]$ for these primes. The sum of the lengths is $(b/2+o(1))m$. Applying the dyadic prime-pair input with $B=3.5$ on $p\in(m/2,m]$ (interval length $m/2$) together with $\sum_{h\ge1}(\ell-4h)_+\mathfrak S_{\mathrm{HL}}(2h)\sim \ell^2/4$, the sum of all pairwise intersection sizes (unordered pairs $p<q$) is at most $\frac{B(m/2)}{(\ln m)^2}\cdot\frac{\ell^2}{4} = (Bb^2/8+o(1))m$, so the second moment of the covering multiplicity is at most $(b/2+Bb^2/4+o(1))m$. Cauchy–Schwarz gives
$$
|U|\ \ge\ \left(\frac{b}{2+Bb}+o(1)\right)m.
$$
To reconstruct on this union, order the cutoffs $t_i=2p_i$ increasingly. Truncate the block ending at $t_i-2$ by discarding indices less than the previous cutoff $t_{i-1}$, when there is one. The truncated blocks are disjoint, and their union is $U$ with just the positions $t_i-1$ removed. Each block is determined uniquely by the congruence for its own cutoff once the outside positions and previous blocks are fixed. Consequently at least $(b/(2+Bb)+o(1))m$ positions are determined, since there are only $O(m/\ln m)$ cutoffs. Taking $b$ arbitrarily close to $1/\ln3$ gives the claimed exponent $\sigma = \frac{1}{2\ln3+3.5} > 0.175$.

### Density-one exclusion by nearby prime multiples

The later [offset sieve](OFFSET_SIEVE.md) strengthens the bound for possible minima to $O(X\exp(-c(\log X)^{1/3}))$ for some $c>0$, using several offsets. It does not address the gcd restricted to primes dividing $m+1$.

Let $E(X)$ count minima $m\le X$ that occur in some perfect-power factorial sum, allowing all finite supports and all exponents $k\ge2$. Then
$$
E(X)\ll \frac{X}{(\ln X)^{1/250}}
$$
as $X\to\infty$. In fact for all but this many $m$ there are primes whose valuations are fixed across all factorial sums starting at $m$, and whose positive fixed valuations have gcd one. This uses offsets beyond $m+1$ and makes no assertion about the gcd restricted to primes dividing $m+1$.

Work first on $X\le m\le2X$, and set $H=\lfloor\ln X/(4\ln\ln X)\rfloor$, $Y=X^{3/5}$ and $V=3X^{2/5}$. For $t\in[m+3,m+H]$ with a prime factor $p>Y$, write $t=ap$. This large prime factor is unique, satisfies $p^2>t$, and exceeds both $H$ and $2(H-1)!$ for large $X$. Also $m=t-d$ with $3\le d\le H$. The local exclusion above gives, for every factorial sum starting at $m$, the locked valuation $v_p(m!)=a-1$. We use $a>1$ to obtain positive valuations. In that case $2\le a\le V$.

**Many locked valuations and exclusion of small divisors.** Write $Q=(\ln X)^{1/250}$. For any integer $1\le q\le Q$, let $Z=\lfloor X/q\rfloor$, $h=\lfloor H/(2q)\rfloor$, and $x=\lceil(m+3)/q\rceil$. Apart from $O(q)$ choices of $m$ at the endpoints, $Z\le x\le2Z$. For large $X$ the multiples $qn$ with $x\le n\le x+h$ are all in $[m+3,m+H]$.

The indicator of integers all of whose prime factors are at most $Y$ is multiplicative. Its mean on $[Z,2Z]$ is at most $1-3/8$ for all sufficiently large $X$, uniformly in these $q$. Indeed primes in $(Y,X^{9/10}]$ give distinct sets of multiples in $[Z,2Z]$ because $Y^2>2Z$. There are $Z/p+O(1)$ such multiples for each prime $p$, and their total, divided by $Z$, is $\ln(3/2)+o(1)>3/8$ by Mertens' theorem. The $O(1)$ errors contribute $o(1)$ uniformly since $Z\gg X/Q$.

Apply Matomäki–Radziwiłł's uniform short-interval estimate with tolerance $1/4$ to this indicator. Its extra error $O(\ln\ln h/\ln h)$ is at most $1/16$ for sufficiently large $X$, uniformly in $q\le Q$, and $\ln Z=(1-o(1))\ln X$ uniformly in $q\le Q$. Thus there are $\gg h$ integers $n\in[x,x+h]$ with a prime factor exceeding $Y$, outside at most
$$
O\!\left(q+X\left(\frac{(\ln h)^{1/3}}{h^{1/100}}+\frac1{(\ln X)^{1/50}}\right)\right)
$$
choices of $m$. Here each exceptional $x$ arises from at most $q$ different minima. Summing over $q\le Q$ gives $O(X/(\ln X)^{1/250})$ since $h\gg(\ln X)^{1-1/250}/\ln\ln X$. This use of the theorem allows the multiplicative function to depend on $X$. [Matomäki–Radziwiłł, *Multiplicative functions in short intervals*, Theorem 1](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf)

For $q\ge2$ the resulting $t=qn$ has a large prime factor $p>Y>q$, so $q\mid t/p$ and $q\nmid t/p-1$. For $q=1$, choose a fixed small $\gamma>0$ so that the interval produces at least $2\gamma H$ such $t$. Those $t$ which are themselves primes can be removed outside another $O(X/\ln X)$ exceptional minima: there are $O(X/\ln X)$ primes in $[X,3X]$, each contained in at most $H$ windows, and discard the windows containing at least $\gamma H$ primes. We are left with at least $\gamma H$ different $t$ with cofactors $a>1$ and locked valuations $a-1$.

**Simultaneous bound for the remaining divisors.** Fix an integer $q>Q$. If all the positive locked valuations in one of the remaining windows are divisible by $q$, that window contains $\gg H^2$ pairs $t,t+b$ with $1\le b\le H$, $t=ap$, $t+b=er$, $p,r$ prime and $2\le a,e\le V$, $a,e\equiv1\bmod q$. Each such pair occurs in at most $H$ windows. We bound their total in $[X,3X]$.

For $g=\gcd(a,e)$ and $l=\operatorname{lcm}(a,e)$ the pair requires $g\mid b$. If this holds, write $t=t_0+ls$ as in the separated-cutoff count. The two linear forms for $p,r$ have determinant $b/g$ and leading coefficients $l/a,l/e$. Since $l\le V^2\ll X^{4/5}$, the parameter interval may be taken of length $\asymp X/l\gg X^{1/5}\to\infty$ (absorbing the $+1$ error term in Lemma 2.2), and its logarithm is $\gg\ln X$. The same uniform two-form sieve gives at most
$$
\ll \frac{X}{l(\ln X)^2}W(a)W(e)W(b),
\qquad W(u)=\prod_{p\mid u}\left(1+\frac{C}{p}\right)
$$
pairs, for an absolute $C>0$. Summing $W(b)$ over multiples of $g$ up to $H$ contributes $\ll (H/g)W(g)$, using submultiplicativity and $\sum_{v\le u}W(v)\ll u$. As $gl=ae$ and $W(g)\le W(a)W(e)$, the total pair count at modulus $q$ is at most
$$
\ll \frac{XH}{(\ln X)^2}
\left(\sum_{\substack{2\le a\le V\\ a\equiv1\bmod q}}\frac{W(a)^2}{a}\right)^2.
$$

For $2\le q\le\ln X$, the last sum is $O((\ln X)/q)$. To verify it, majorize $W(a)^2$ by $\prod_{p\mid a}(1+C_1/p)$ with a fixed $C_1>0$. Expand this product over squarefree divisors $d\mid a$. On a dyadic interval $T\le a<2T$ starting at $T\ge q$, the contribution from $d\le\sqrt T$ to the unweighted sum of $W(a)^2$ is at most
$$
\sum_{\substack{d\le\sqrt T\\d\text{ squarefree}}}\frac{C_1^{\omega(d)}}{d}
\left(\frac{T}{qd}+1\right)
\ll \frac{T}{q}+(\ln(2T))^{C_1}.
$$
Only $d$ coprime to $q$ can occur, and for those $d$ the count comes from a single class modulo $qd$. For $d>\sqrt T$ the divisor weights on one $a$ sum to $O(T^{-1/4})$, using $C_1^{\omega(d)}\ll_\epsilon d^\epsilon$ and the divisor bound. This part contributes $O(T/q)$ since $T\ge q$. Dividing by $T$ and summing over the dyadic intervals starting at $q$ gives $O((\ln X+(\ln(2q))^{C_1})/q)$, as needed. For $q>\ln X$ use instead $W(a)^2\ll(\ln\ln X)^{C_1}$ uniformly for $a\le V$. This follows by splitting prime divisors at $\ln X$ and applying Mertens' bound to the smaller primes. Summing $1/(1+qj)$ over integers $j\ge1$ then bounds the sum by $O((\ln\ln X)^{C_1}(\ln X)/q)$.

Divide the pair count by a constant times $H$ to bound the number of windows at a given $q$, and sum over all integers $Q<q<V$ (extending the tail sum to $\infty$ as an upper bound). The contribution is
$$
\ll X\left(\sum_{q>Q}\frac1{q^2}
+(\ln\ln X)^{2C_1}\sum_{q>\ln X}\frac1{q^2}\right)
\ll \frac{X}{(\ln X)^{1/250}}.
$$
Together with the small-divisor estimate, this excludes every possible common prime divisor of the locked valuations outside the stated exceptional set. Thus no power of exponent at least two can start at these minima. Summing dyadically gives the bound for $E(X)$.

### Bounds valid for every sufficiently large $m$

The forward lower bound on p. 562 of [Baker–Harman–Pintz (2001)](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) gives a Chebyshev increment of at least $0.09 t^{21/40}$ on $(t,t+t^{21/40}]$. Concatenating these intervals from $x$ gives (A) for $h_0=\lceil2m^{21/40}\rceil$ and $a=0.04$. The unused last portion has length at most $m^{21/40}\le H/2$. Taking logarithms in (B) yields
$$
r\ \ge\ \frac{19}{40}\frac{\ln m}{\ln\ln m}
-O\!\left(\frac{\ln m}{(\ln\ln m)^2}\right).
$$
Inverting gives $m\le\exp((40/19+o(1))r\ln r)$ as $r\to\infty$. Under RH, $\vartheta(t)=t+O(\sqrt t(\ln t)^2)$ gives (A) with $h_0=\lceil C\sqrt m(\ln m)^2\rceil$ for large fixed $C$, replacing $19/40$ by $1/2$. [Schoenfeld, Corollary 1](https://doi.org/10.1090/S0025-5718-1976-0457374-X)

### Stronger lower bound for almost all smallest indices

Fix $\epsilon>0$ and $A>0$. For all but $O_{\epsilon,A}(X/(\ln X)^A)$ integers $m\in[X,2X)$, **every powerful sum starting at $m$ has more than**
$$
\left(\frac{19}{20}-\epsilon\right)\frac{\ln m}{\ln\ln m}
$$
**terms**. Thus the same exclusion holds for all perfect powers simultaneously.

To prove this, choose $\alpha=1/20+\eta$ with $0<\eta<\epsilon$ sufficiently small, and let $h=\lceil(2X)^\alpha\rceil$. [Jia's short-interval theorem](https://doi.org/10.4064/aa-76-1-21-84) gives $\vartheta(t+h)-\vartheta(t)\ge a_0 h$ for all but $O_{\eta,A}(X/(\ln X)^A)$ integers $t$ in $[\lfloor X/2\rfloor,2X]$, for a constant $a_0>0$. Indeed, each interval $(t,t+t^\alpha)$ is contained in $(t,t+h]$, the two lengths differ by at most a bounded factor, and each counted prime has logarithm at least $\ln t$.

Let $E$ be the set of these exceptional $t$. Call a starting point $x\in[\lfloor X/2\rfloor,X]$ bad if some integer $H$ with $4h\le H\le X/2$ satisfies $\#(E\cap[x,x+H))\ge H/4$. There are at most $4|E|$ bad starts. To see this, select the leftmost remaining bad start and one witnessing interval, remove all bad starts in that interval, and repeat. The selected intervals are disjoint, and their total length is at most $4|E|$.

For any other $x$ and any such $H$, at least $H/2$ of the starting points $t=x,\ldots,x+H-h$ are good. Each prime in $(x,x+H]$ is counted in at most $h$ of the intervals $(t,t+h]$, so
$$
h\bigl(\vartheta(x+H)-\vartheta(x)\bigr)
\ \ge\ \sum_{t=x}^{x+H-h}\bigl(\vartheta(t+h)-\vartheta(t)\bigr)
\ \ge\ (a_0/2)hH.
$$
For $x=\lfloor m/2\rfloor$, this supplies (A) with $h_0=4h$ for all but $O_{\eta,A}(X/(\ln X)^A)$ values of $m$, since each $x$ corresponds to at most two $m$. Now (B) gives a lower bound with leading coefficient $1-\alpha$. The choice $\eta<\epsilon$ absorbs the lower-order terms.

The proof also transfers bounds from backward intervals: if a prime-count estimate holds on $[t-t^\alpha,t]$ for most right endpoints $t$, take $t=s+h$ to obtain the lower bound on $(s,s+h]$, choosing $h$ slightly larger than the maximum $t^\alpha$ in the range. With the stated prime-count estimate in [Li, *Primes in almost all short intervals II*, preprint, Theorem 1.1](https://doi.org/10.33774/coe-2025-irnj), the coefficient becomes $21/22-\epsilon$. The $19/20-\epsilon$ bound above uses the published theorem of Jia.

### Explicit four-term bound

For $r=4$, one can exclude powerful sums for every $m\ge e^{2601}$. Set $L=\ln(m/2)\ge2600$ and $E=151.3/L^4$. [Dusart, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4) gives $|\vartheta(t)-t|\le Et$ for $t\ge m/2$. Write $d_j=(n_j-m)/m$.

With $x_0=m/2$, the interval $(x_0,x_0(1+2.1E)]$ has positive Chebyshev increment because $2.1>2+2.1E$. Locking therefore gives $d_2\le2.1E$. For $j=2,3$, if $d_j<0.001$ we have $\ln n_j<L+0.7$, hence $\ln A_j\le md_j(L+0.7)+\ln j$. Take the interval $(n_j/2,n_j/2+H_j]$ with $H_j=\ln A_j+2Em+1$. Provided its endpoint is at most $m$, its Chebyshev increment exceeds $\ln A_j$. A nondividing prime in it then gives
$$
d_{j+1}\le d_j+\frac{2H_j}{m}
\le 2.001L\,d_j+4.01E.
$$
Here $1+2(L+0.7)\le2.001L$ and $2(\ln j+1)/m\le0.01E$, the latter following from $e^L\ge L^6/6!$. The numerical bounds are $d_3<4.21EL$ and $d_4<8.43EL^2$. These same estimates bound the prospective endpoint before using the locking lemma, since $d_j+2H_j/m\le 2.001L d_j+4.01E<0.001$ at both steps. The endpoint is therefore at most $0.5005m$, and the induction applies.

At the final step $\bigl(\vartheta(m)-\vartheta(n_4/2)\bigr)/m\ge (1-d_4)/2-2E>0.499$. But $\ln A_4/m\le d_4(L+0.7)+\ln4/m<0.493$ for $L\ge2600$. This contradicts the final valuation-one locking criterion.

---

## Remaining cases of Erdős Problem #1108

The results above leave several regimes to address:

1. **Quadratic Shifted-Factorial (Brocard–Ramanujan) Tails:** $c + n! = y^2$ where $c = F(P)$ is itself a perfect square ($c = 1, 9, 144, \dots$), including Brocard's $1+n!=y^2$ and the surviving $r=3$, $n_1\ge2$ square tail $144+n!=y^2$ (only $n=7$ through $n\le2\times10^8$).
2. **Non-Power Powerful Shifted Tails:** $c + n! = a^2 b^3$ ($b > 1$ not a square/cube collapse) where $c = F(P)$ is powerful (including $1 + n!$, $8 + n!$, $144 + n!$).
3. **Many-term sums and bounded smallest indices:** Theorem 3 gives a necessary term count when the smallest index is large. For bounded smallest index, further control of the remaining factorials is needed even for fixed term counts. The conditional internal-gap argument applies when an adjacent gap exceeds its threshold.
