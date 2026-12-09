# Four-Term Frontier, Explicit General-$r$ Cutoffs, and Adjacent-Gap $abc$ Bounds

> **Review & Evidence Tier Status:** **Tier 2 paper draft (pending independent peer review)** + **Tier 3 deterministic Python/Numba sieves** (`experiments/four_term_*.py`). None of the new analytic bounds below are formalized in Lean 4 yet. Both global finiteness questions of Erdős Problem #1108 remain open.

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Related Documents:** [docs/COMPLETE_BOUNDARY_THEOREMS.md](COMPLETE_BOUNDARY_THEOREMS.md), [docs/STAGE4_ABC_AND_OPEN_FRONTIER.md](STAGE4_ABC_AND_OPEN_FRONTIER.md)

---

## 1. Explicit General-$r$ Bound for Every Number of Summands

For every integer $r\ge2$, any powerful sum of $r$ distinct factorials has smallest index $m$ satisfying
$$
m<2\exp\!\bigl(100r^2\ln^2(10r)\bigr).
$$
To prove this, suppose $L=\ln(m/2)\ge L_0=100r^2\ln^2(10r)$ and put $E=10L^2\exp(-0.8\sqrt L)$. Johnston–Yang's Corollary 1.2 gives $|\vartheta(x)-x|\le Ex$ for $x\ge m/2$, since $10s^2\exp(-0.8\sqrt{s})$ decreases for $s\ge L_0$ and bounds their relative error at $s=\ln x$.

We have $E(8L)^r<0.01$. Indeed, with $t=\ln(10r)$, at $L_0$ one has $0.8\sqrt{L_0}=8rt$ and $\ln L_0=2t+2\ln t<2.75t$. Thus $\ln1000+r\ln8+(r+2)\ln L_0<(1.2+1+5.5)rt<8rt$. The difference $0.8\sqrt L-(r+2)\ln L$ increases for $L\ge L_0$. Also $Em\ge\ln r$, since $Em=20L^2\exp(L-0.8\sqrt L)>L\ge\ln r$ in this range.

Write $D_j=n_j-m$, and induct on $D_j\le Em(8L)^{j-1}$. For any $j<r$, from $n_j/2$ take an interval of length $H=D_j(L+1)+4Em$. Its proposed endpoint is $(m+D_j+2H)/2<0.505m$, because $D_j+2H=(2L+3)D_j+8Em\le Em(8L)^j$. Thus the prime weight on it is at least $H-2Em>D_j(L+1)+\ln r\ge\ln A_j$. A prime in this interval fails to divide $A_j$, so the valuation-one argument forces $D_{j+1}\le D_j+2H$, completing the induction from $D_1=0$. At the final step $\ln A_r\le D_r(L+1)+Em<0.02m$, whereas $\vartheta(m)-\vartheta(n_r/2)>0.47m$. A prime in $(n_r/2,m]$ fails to divide $A_r$, giving valuation one and a contradiction. [Johnston–Yang, Corollary 1.2 and Table 1](https://arxiv.org/pdf/2204.01980#page=2)

---

## 2. Progressive Four-Term Explicit Cutoffs ($e^{2501} \to 2e^{35} \to 2.4 \times 10^{10}$)

### 2.1 Four-term cutoff at $e^{2501}$

Every powerful four-term sum has $m=n_1<e^{2501}$. Set $L=\ln(m/2)\ge2500$, $E=151.3/L^4$, and $d_j=(n_j-m)/m$. Dusart's estimate gives $|\vartheta(t)-t|\le Et$ for $t\ge m/2$. The interval $(m/2,(1+2.01E)m/2]$ contains a prime because its length exceeds the endpoint errors. Locking gives $d_2\le2.01E$.

For $j=2,3$, take $z=n_j/2+m[d_j(L+0.7)+1.005E]$. In order, $d_2\le2.01E$ and $d_3\le4.05EL$ give $z<0.501m$ and $n_j\le1.001m$ by substitution. Hence $\ln n_j\le L+0.7$, the endpoint errors sum to at most $1.002Em$, and $\ln j/m<0.001E$. The interval's prime weight exceeds $\ln A_j$, so it contains a prime not dividing $A_j$. Locking yields $d_{j+1}\le2.001L d_j+2.01E$, giving the claimed bound on $d_3$ and then $d_4\le8.2EL^2$.

Finally $(\vartheta(m)-\vartheta(n_4/2))/m\ge(1-d_4)/2-2E>0.499$, whereas $\ln A_4/m\le d_4(L+0.7)+\ln4/m<0.497$. Final locking gives a contradiction. The interval verifier (`experiments/verify_boundary_constants.py`) separately checks the older cutoff $e^{3001}$. [Dusart, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4)

### 2.2 Four-term cutoff at $2e^{35}$

In fact any powerful four-term sum satisfies $m<2e^{35}$. For $35\le L=\ln(m/2)\le2500$ one may use $E=0.053/L^3$ in $|\vartheta(t)-t|\le Et$ for $m/2\le t\le m$. For $35\le L\le57$, Johnston–Yang's Lemma 2.2 applies on the whole interval, since $m\le2e^{57}<2.169\cdot10^{25}$. The relative error is bounded by $L^2e^{-L/2}/25$, and $L^5e^{-L/2}/25$ decreases for $L\ge35$ and is below $0.053$ at 35. For $57\le L\le500$, use the all-$t\ge e^{57}$ bound $4.5096\cdot10^{-11}$ in Table 2 of Fiori–Kadiri–Swidinsky. For $500\le L\le2500$, use their Table 3 bound $1.6341\cdot10^{-12}$ for $t\ge e^{500}$. Multiplying the respective errors by $500^3$ and $2500^3$ gives values below $0.053$. [Johnston–Yang, Lemma 2.2](https://arxiv.org/pdf/2204.01980) · [Fiori–Kadiri–Swidinsky, Tables 2–3](https://arxiv.org/pdf/2206.12557)

As above, $d_2\le2.01E$. For $j=2,3$ take $z=n_j/2+m[d_j(L+0.7)+1.05E]$. The successive bounds $d_2\le2.01E$, $d_3\le4.23EL$ give $z<0.51m$ and $n_j<1.001m$. The sum of endpoint errors is then below $1.02Em$, and $\ln4/m<0.001E$ since $L\ge35$. The interval prime weight exceeds $\ln A_j$, so locking gives $d_{j+1}\le2.07L d_j+2.1E$. In order this yields $d_3\le4.23EL$ and $d_4\le9EL^2$. The last prefix has $\ln A_4/m\le d_4(L+0.7)+\ln4/m<0.488$, while $(\vartheta(m)-\vartheta(n_4/2))/m\ge(1-d_4)/2-2E>0.49$. This contradicts the final locking criterion. The preceding cutoff argument covers $L\ge2500$.

### 2.3 Four-term cutoff at $2.4\cdot10^{10}$ using verified prime gaps

No powerful four-term sum has minimum $m\ge2.4\cdot10^{10}$. It suffices by the preceding cutoff to take $2.4\cdot10^{10}\le m<2e^{35}$. In each range below, the first gap above $G$ starts beyond $0.51m$, by Table 8 of Oliveira e Silva–Herzog–Pardi. Thus the $K$-th prime strictly above any $u$ used below lies at most $GK$ above it if $u+GK\le0.51m$. [Verified prime-gap table](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf#page=18)

| Range for $m$ | $G$ | First start of a gap above $G$ | Upper bound for $D_4$ |
|---|---:|---:|---:|
| $[2.4\cdot10^{10},4\cdot10^{10})$ | 382 | 20678048297 | 476019368 |
| $[4\cdot10^{10},4.9\cdot10^{10})$ | 394 | 25056082087 | 522400660 |
| $[4.9\cdot10^{10},7\cdot10^{10})$ | 456 | 127976334671 | 809510352 |
| $[7\cdot10^{10},10^{12})$ | 535 | 738832927927 | 1306698980 |
| $[10^{12},2e^{35})$ | 1200 | 80873624627234849 | 14715760800 |

Let $D_j=n_j-m$. If $D_j\le0.02m$, then $A_j\le j\,n_j^{D_j}$ and $\ln A_j/\ln(m/2)<1.031D_j+1$, since $\ln(2.04)<0.031\ln(m/2)$. Taking $K=\lceil1.031D_j\rceil+1$, the product of the first $K$ primes above $n_j/2$ exceeds $A_j$. If $n_j/2+GK\le0.51m$, one fails to divide $A_j$, and the valuation-one argument forces $D_{j+1}\le D_j+2GK$. Starting at $D_1=0$, iterate this bound three times to obtain the tabulated bounds. In each range all recurrence bounds stay below $0.02m$, so each proposed endpoint $n_j/2+GK=(m+D_j+2GK)/2$ stays below $0.51m$.

At the final step, $\ln A_4/m\le[\ln4+D_4\ln(1.02m)]/m<0.478$. With $D_4$ replaced by its uniform bound in each range, the expression decreases in $m$. At the five lower endpoints in order, one may bound $\ln(1.02m)$ by $24,25,25,25,28$, respectively. Johnston–Yang's estimate gives $|\vartheta(t)-t|<0.001t$ for $m/2\le t\le m$. Consequently $[\vartheta(m)-\vartheta(n_4/2)]/m\ge0.999-1.001(0.51)>0.488$. Some prime in $(n_4/2,m]$ therefore fails to divide $A_4$ and has valuation one in the full sum, a contradiction. [Johnston–Yang, Lemma 2.2](https://arxiv.org/pdf/2204.01980)

---

## 3. Deterministic Four-, Five-, and Six-Term Sieves ($5 \le n_1 \le 10^6$)

### 3.1 Four-term minima from 5 through $10^6$

If a powerful sum of four distinct factorials has $5\le n_1\le1000$, then $n_1\in\{6,10,12,14,17\}$ from the initial sieve, and after refinement (`--refine-powerful`), $n_1\in\{6,10,14\}$. The [exact prefix sieve](../experiments/four_term_prefix_sieve.py) uses primes up to 2000, verified by trial division. At each prefix, if its sum has valuation one at a tested prime $p$, every completion must choose its next index below $2p$, because all later factorials from $2p$ onward are divisible by $p^2$. The sieve enumerates that full range. If no witness is found, the prefix is counted as unresolved. The sieve leaves 10,705 full quadruples and 54 triples without small-prime witnesses. The existing three-term certificates provide a verified valuation-one prime for each of those 54 triples, giving a fourth-index bound below $4\times10^{100}$ on every residual branch.

There are no perfect powers of any exponent in $5\le n_1\le1000$. For each of the 54 residual triples, write $c=n_1!+n_2!+n_3!$. The valuations $e=v_p(c)>0$ at the tested primes persist once $n_4\ge p(e+1)$. Their gcd is exactly two for every residual triple, leaving only squares beyond the common locking threshold. For each triple the sieve finds an odd prime $p$ for which $c/p^{v_p(c)}$ is a quadratic nonresidue modulo $p$, verified by Euler's criterion. This excludes squares for $n_4\ge p(v_p(c)+1)$. The sieve checks every fourth index below the combined threshold and the 10,705 residual full quadruples directly; none of these 10,903 tuples gives a perfect power.

The run `python -O experiments/four_term_prefix_sieve.py --refine-powerful` uses an additional prime-product gcd through $10^6$ and verifies each proposed witness by trial division and exact tests modulo $p$ and $p^2$, excluding 4,843 of the 10,705 complete quadruples as non-powerful and leaving minima $6,10,14$ (counts 4,748, 1,021, 93).

The normalized sieve extends the powerful-number exclusion to $1001\le n_1\le30000$, and the [compiled verifier](../experiments/four_term_prefix_sieve_fast.py) (NumPy/Numba) excludes every powerful sum of at most four terms with $30001\le n_1\le10^6$:

```text
python -O experiments/four_term_prefix_sieve.py --min-start 1001 --max-start 5000
python -O experiments/four_term_prefix_sieve.py --normalized --min-start 1001 --max-start 30000
python -O experiments/four_term_prefix_sieve_fast.py --min-start 30001 --max-start 1000000
```

Together with the direct power checks for $5\le n_1\le1000$, this excludes every four-term perfect power with $5\le n_1\le10^6$, and leaves $10^6 < m < 2.4\times 10^{10}$ as the remaining gap for $m \ge 1001$ four-term powerful sums.

### 3.2 Five- and six-term exclusions

The normalized sieve works for a specified maximum number of terms and excludes all powerful sums of at most five terms for $1001\le n_1\le5000$, of at most six terms for $1001\le n_1\le1100$, and of arbitrary term count for $1027\le m\le1043$ (where the search tree reaches depth at most 15):

```text
python -O experiments/four_term_prefix_sieve.py --normalized --terms 5 --min-start 1001 --max-start 5000
python -O experiments/four_term_prefix_sieve.py --normalized --terms 6 --min-start 1001 --max-start 1100
python -O experiments/four_term_prefix_sieve.py --normalized --terms 16 --min-start 1027 --max-start 1043
```

---

## 4. Unrestricted Term Count Near Twice a Prime & Adjacent-Gap Density Bound

Let $p$ be prime, let $p\le m\le2p-1$, and put $d=2p-1-m$. If $d=0$, or if $d\ge2$ and $p>3d!$, then every finite sum of distinct factorials with smallest index $m$ has valuation exactly one at $p$. In particular, every such sum is excluded from both parts of Problem #1108, regardless of its number of terms or largest index.

All factorials at indices at least $2p$ vanish after division by $p$ and reduction modulo $p$. For $0\le j\le d$, Wilson's theorem and backward division give $(2p-1-j)!/p\equiv(-1)^j/j!\pmod p$. When $d=0$, only the smallest index contributes, with reduced residue $1$. Otherwise multiply the normalized sum by $d!$ modulo $p$. The resulting residue is represented by the integer
$$
N=(-1)^d+\sum_{j\in J}(-1)^j\frac{d!}{j!},\qquad J\subseteq\{0,\ldots,d-1\}.
$$
Every summand after the leading term is divisible by $d$, so $N\equiv(-1)^d\pmod d$ and $N\ne0$ for $d\ge2$. Also $|N|\le d!\sum_{j=0}^d1/j!<3d!<p$. Hence the residue is nonzero modulo $p$, as required. The excluded case $d=1$ admits cancellation when the next index is $2p-1$.

**Logarithmic windows and adjacent prime-gap lower density.** Take $0<c<1/\ln2$ and $D=\lfloor c\ln X\rfloor$. Among primes $\sqrt X<p\le X$, call $p$ exceptional if it divides one of the integers $N$ above for $2\le d\le D$. Each $N$ is nonzero and has at most $2\ln(3D!)/\ln X=O(\ln\ln X)$ prime divisors exceeding $\sqrt X$, and there are fewer than $2^{D+1}$ integers $N$, so exceptional primes number $O(X^{c\ln2}\ln\ln X)=o(X/\ln X)$.

Writing $g_i=p_{i+1}-p_i$, in each disjoint interval $[2p_i,2p_{i+1}-1]$ the last $\min(2g_i,D+1)$ minima lie in the window of $p_{i+1}$ (minus at most one $d=1$ position). Removing exceptional right endpoints and small primes gives
$$
\frac{E(2X)}{2X}\ge\frac{1}{X}\sum_{p_i\le X}\min\!\left(g_i,\frac{D+1}{2}\right)-o(1).
$$
With $B=3.454$ in the Hardy–Littlewood normalization ($\sum_{1\le h\le T}\mathfrak{S}_{\mathrm{HL}}(2h)\sim 2T$, so $\sum_{2h\le \lambda\ln X}\mathfrak{S}_{\mathrm{HL}}(2h)\sim \lambda\ln X$), the Fouvry–Grupp upper bound counts at most $(B\lambda + o(1))X/\ln X$ gaps $g_i \le \lambda\ln X$, giving the lower bound $(\ln X/X)\#\{p_i\le X : g_i > \lambda\ln X\} \ge 1 - B\lambda - o(1)$ for $0<\lambda<1/B$. Taking $c > 2/B$ (e.g., $c = 1 < 1/\ln 2$) and applying Fatou's lemma yields
$$
\liminf_{Y\to\infty}\frac{E(Y)}{Y}\ge\int_0^{1/B}(1-B\lambda)\,d\lambda=\frac{1}{2B}=\frac{1}{6.908}>0.1447.
$$
*(Note: The second-moment Cauchy–Schwarz argument in Draft PR #8's `COMPLETE_BOUNDARY_THEOREMS.md` gives the stronger unconditional lower density $\frac{1}{2\ln 2 + 3.454} > 0.2066$.)*

---

## 5. Small-Minimum Four-Term Branches ($n_1 \in \{1, 2, 3, 4\}$)

### 5.1 Four-term perfect powers starting at 2, 3, or 4

Write the third and fourth indices as $a<b$. For a powerful sum with smallest index 2 the next index must be 3; with smallest index 3 every sum has $v_2 = 1$; with smallest index 4 the next index must be 5.
- For $(2,3)$: $a=4$ allows only exponent 5 when $b\ge8$; $a=5$ allows only exponent 7 when $b\ge10$; $a=6$ is excluded even for powerful numbers ($v_7(728)=1 \implies b < 14$, verified); $a\ge 7$ leaves only cubes.
- For $(4,5)$: $a=6$ locks $(v_2,v_3)=(5,3)$ when $b\ge9$; $a=7$ leaves only squares ($5184+b!=y^2$); $a=8$ is excluded for squares when $b\ge11$ ($40464 \equiv 6 \pmod{11}$); $a\ge9$ leaves only squares.
- **Fifth- and seventh-power tails ($32+n!=y^5$, $128+n!=y^7$):** Empty for $n\ge8,10$ via primes $p\not\equiv 1 \pmod q$ dividing $y/2-1$ combined with explicit Bennett–Martin–O'Bryant–Rechnitzer progression bounds (`arXiv:1802.00085`) and exact root checks for $n<1000$.
- **Cube branch $8+a!+b!=y^3$ ($7\le a\le 10^6$, arbitrary $b>a$):** Excluded via `python -O experiments/four_term_cube_sieve.py --max-index 1000000` (999,994 third indices and 32,846,201 finite pairs).
- **Square branch $144+a!+b!=y^2$ ($9\le a\le 10^6$, arbitrary $b>a$, plus $5184+b!=y^2$ through $10^6$):** Excluded via `--square` and `--square-tail` modes of `experiments/four_term_cube_sieve.py`.
- **Span lower bound after $(2,3)$:** For any nonempty $S$ with $a=\min S\ge6$, $b=\max S$, if $8+\sum_{j\in S}j!=y^3$ then $b>1.4a$ for $a\ge e^{52}$, and $b>ca$ for any fixed $1\le c<3/2$ and large $a$.
- **Wilson + Chebotarev families:** $a=p-1, p-2$ exclude $(2/3+o(1))\pi(X)$ third indices $a\le X$ for $8+a!+b!=y^3$; $a=p-1$ excludes $(1/2+o(1))\pi(X)$ third indices for $144+a!+b!=y^2$.

### 5.2 Uniform span bound after $1!$ for odd perfect powers

For every real $1\le c<3/2$, there is an $a_0(c)$ such that if $S$ is a nonempty finite set of indices with $a=\min S\ge a_0(c)$ and $b=\max S$, and $1+\sum_{j\in S}j!$ is a proper odd power $y^q$, then $b>ca$ (uniformly in the odd exponent $q$ and $|S|$), using $v_2(a!)\ln 2 \le \ln(y-1) \implies q \le 3\ln a$, PNT in AP for $q\in\{3,5,7\}$, and Montgomery–Vaughan Brun–Titchmarsh for $11\le q\le 3\ln a$.

### 5.3 Four-term squares starting at 1

The verifier `experiments/four_term_one_square_sieve.py` treats $1+a!+b!+c!=y^2$ for $2\le a\le1000$ ($b$ unbounded for $a\notin\{4,5,7\}$, $b\le 10{,}000$ for $a\in\{4,5,7\}$), checking 503,134 finite candidates with exact integer square roots. The only closed-branch square is $1+4!+8!+9!=635^2$, leaving the two square-prefix tails $9+c!=y^2$ (unique solution $c=6$, $27^2$, verified through $10^6$) and $841+c!=y^2$ (no solution through $10^6$). Moreover, for any $n\ge 11$, at most one of $n!+\{1,9,144,841,5184\}$ can be a square.

---

## 6. Conditional $abc$ Finiteness Strengthening ($k \ge r - 1$ for $n_1 \ge 2$)

Extending [docs/STAGE4_ABC_AND_OPEN_FRONTIER.md](STAGE4_ABC_AND_OPEN_FRONTIER.md) Theorem 2.1: for $n_1 \ge 2$ and fixed $r \ge 3$, Bertrand's postulate on $n_1$ also bounds $n_2 < 2p = O_r(1)$ (treating $n_1=2,3$ with $p=2$), so $N - O_r(1)$ is covered by at most $r - 2$ adjacent gaps from $n_2$ onward. Conditional on the $abc$ conjecture:
1. For each fixed $r \ge 3$ with $n_1 \ge 2$, only finitely many $r$-term factorial sums are perfect powers of any exponent $k \ge r - 1$ (covering all four-term $k \ge 3$ in that regime).
2. For any fixed nonempty prefix followed by exactly two indices $a < b$, an infinite sequence of powerful sums must satisfy $a/b \to 1/2$ (applying in particular to $8 + a! + b!$ and $144 + a! + b!$).
