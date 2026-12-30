# Four-Term Frontier, Explicit General-$r$ Cutoffs, and Adjacent-Gap $abc$ Bounds

> **Review & Evidence Tier Status:** **Tier 2 paper draft (pending independent peer review)** + **Tier 3 deterministic Python, Numba, and C11 sieves** (`experiments/four_term_*.py`). None of the new analytic bounds below are formalized in Lean 4 yet. Both global finiteness questions of Erdős Problem #1108 remain open.

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Related Documents:** [docs/COMPLETE_BOUNDARY_THEOREMS.md](COMPLETE_BOUNDARY_THEOREMS.md), [docs/STAGE4_ABC_AND_OPEN_FRONTIER.md](STAGE4_ABC_AND_OPEN_FRONTIER.md)

---

**Notation and prime locking.** A positive integer is powerful if every prime divisor occurs with valuation at least two. For indices $m=n_1<\cdots<n_r$, let $A_j=\sum_{i\le j}n_i!/m!$ and $D_j=n_j-m$. Then $A_j\le j n_j^{D_j}$. If $n_j/2<p\le m$ and $p\nmid A_j$, the prefix has valuation one at $p$, because $p\le m<2p$. Any powerful completion must have $n_{j+1}<2p$, since every factorial from $(2p)!$ onward is divisible by $p^2$. At $j=r$ such a prime excludes the sum. An interval in $(n_j/2,m]$ whose prime weight exceeds $\ln A_j$ contains such a prime.

The [interval audit](../experiments/verify_four_term_constants.py) checks the numerical inequalities below at 80 decimal digits and generates [machine-readable results](../experiments/four_term_constants_audit.json). Published prime-distribution estimates and Table 8 record coverage are inputs to the argument.

## 1. Explicit General-$r$ Bound for Every Number of Summands

For every integer $r\ge2$, any powerful sum of $r$ distinct factorials has smallest index $m$ satisfying
$$
m<2\exp\!\bigl(100r^2\ln^2(10r)\bigr).
$$
To prove this, suppose $L=\ln(m/2)\ge L_0=100r^2\ln^2(10r)$ and put $E=10L^2\exp(-0.8\sqrt L)$. Johnston–Yang's Corollary 1.2 gives $|\vartheta(x)-x|\le Ex$ for $x\ge m/2$, since $10s^2\exp(-0.8\sqrt{s})$ decreases for $s\ge L_0$ for $s=\ln x\ge L_0$. The first row of Table 1, with the $0.01$ addition in Corollary 1.2, gives the relative bound $9.40s^{1.515}e^{-0.8274\sqrt s}$, which is below the chosen envelope there.

We have $E(8L)^r<0.01$. Indeed, with $t=\ln(10r)$, at $L_0$ one has $0.8\sqrt{L_0}=8rt$ and $\ln L_0=2t+2\ln t<2.75t$. Thus $\ln1000+r\ln8+(r+2)\ln L_0<(1.2+1+5.5)rt<8rt$. The difference $0.8\sqrt L-(r+2)\ln L$ increases for $L\ge L_0$. Also $Em\ge\ln r$, since $Em=20L^2\exp(L-0.8\sqrt L)>L\ge\ln r$ in this range.

Write $D_j=n_j-m$, and induct on $D_j\le Em(8L)^{j-1}$. For any $j<r$, from $n_j/2$ take an interval of length $H=D_j(L+1)+4Em$. Its proposed endpoint is $(m+D_j+2H)/2<0.505m$, because $D_j+2H=(2L+3)D_j+8Em\le Em(8L)^j$. This is equality in the upper bound when $j=1$ and follows from $2L+3+1/L<8L$ when $j\ge2$. Consequently $\ln n_j<L+1$. Thus the prime weight on it is at least $H-2Em>D_j(L+1)+\ln r\ge\ln A_j$. A prime in this interval fails to divide $A_j$, so the valuation-one argument forces $D_{j+1}\le D_j+2H$, completing the induction from $D_1=0$. At the final step $\ln A_r\le D_r(L+1)+Em<0.02m$, whereas $\vartheta(m)-\vartheta(n_r/2)>0.47m$. A prime in $(n_r/2,m]$ fails to divide $A_r$, giving valuation one and a contradiction. [Johnston–Yang, Corollary 1.2 and Table 1](https://arxiv.org/pdf/2204.01980#page=2)

---

## 2. Progressive Four-Term Explicit Cutoffs ($e^{2501} \to 2e^{35} \to 2.4 \times 10^{10} \to 5\times10^8 \to 36{,}500{,}000$)

### 2.1 Four-term cutoff at $e^{2501}$

Every powerful four-term sum has $m=n_1<e^{2501}$. Set $L=\ln(m/2)\ge2500$, $E=151.3/L^4$, and $d_j=(n_j-m)/m$. Dusart's estimate gives $|\vartheta(t)-t|\le Et$ for $t\ge m/2$. The interval $(m/2,(1+2.01E)m/2]$ contains a prime because its length exceeds the endpoint errors. Locking gives $d_2\le2.01E$.

For $j=2,3$, take $z=n_j/2+m[d_j(L+0.7)+1.005E]$. In order, $d_2\le2.01E$ and $d_3\le4.05EL$ give $z<0.501m$ and $n_j\le1.001m$ by substitution. Hence $\ln n_j\le L+0.7$, the endpoint errors sum to at most $1.002Em$, and $\ln j/m<0.001E$. The interval's prime weight exceeds $\ln A_j$, so it contains a prime not dividing $A_j$. Locking yields $d_{j+1}\le2.001L d_j+2.01E$, giving the claimed bound on $d_3$ and then $d_4\le8.2EL^2$.

Finally $(\vartheta(m)-\vartheta(n_4/2))/m\ge(1-d_4)/2-2E>0.499$, whereas $\ln A_4/m\le d_4(L+0.7)+\ln4/m<0.497$. Final locking gives a contradiction. The interval verifier (`experiments/verify_boundary_constants.py`) separately checks the older cutoff $e^{3001}$. [Dusart, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4)

### 2.2 Four-term cutoff at $2e^{35}$

In fact any powerful four-term sum satisfies $m<2e^{35}$. For $35\le L=\ln(m/2)\le2500$ one may use $E=0.053/L^3$ in $|\vartheta(t)-t|\le Et$ for $m/2\le t\le m$. For $35\le L\le57$, Johnston–Yang's Lemma 2.2 applies on the whole interval, since $m\le2e^{57}<2.169\cdot10^{25}$. The relative error is bounded by $L^2e^{-L/2}/25$, and $L^5e^{-L/2}/25$ decreases for $L\ge35$ and is below $0.053$ at 35. For $57\le L\le500$, use the all-$t\ge e^{57}$ bound $4.5096\cdot10^{-11}$ in the $\vartheta$ column of the detailed Table 2 of Fiori–Kadiri–Swidinsky. For $500\le L\le2500$, use $1.6341\cdot10^{-12}$ from the $\ln x_0=500$ row of the same detailed table. In the first range the lower endpoint satisfies $t\ge e^{35}>599$. Multiplying the respective errors by $500^3$ and $2500^3$ gives values below $0.053$. [Johnston–Yang, Lemma 2.2](https://arxiv.org/pdf/2204.01980) · [Fiori–Kadiri–Swidinsky, detailed Table 2](https://www.cs.uleth.ca/~fiori/Docs/PrimeCountingTables.pdf)

As above, $d_2\le2.01E$. For $j=2,3$ take $z=n_j/2+m[d_j(L+0.7)+1.05E]$. The successive bounds $d_2\le2.01E$, $d_3\le4.23EL$ give $z<0.51m$ and $n_j<1.001m$. The sum of endpoint errors is then below $1.02Em$, and $\ln4/m<0.001E$ since $L\ge35$. The interval prime weight exceeds $\ln A_j$, so locking gives $d_{j+1}\le2.07L d_j+2.1E$. In order this yields $d_3\le4.23EL$ and $d_4\le9EL^2$. The last prefix has $\ln A_4/m\le d_4(L+0.7)+\ln4/m<0.488$, while $(\vartheta(m)-\vartheta(n_4/2))/m\ge(1-d_4)/2-2E>0.49$. This contradicts the final locking criterion. The preceding cutoff argument covers $L\ge2500$.

### 2.3 Four-term cutoff at $2.4\cdot10^{10}$ using verified prime gaps

No powerful four-term sum has minimum $m\ge2.4\cdot10^{10}$. It suffices by the preceding cutoff to take $2.4\cdot10^{10}\le m<2e^{35}$. In each range below, the first gap above $G$ starts beyond $0.51m$, by Table 8 of Oliveira e Silva–Herzog–Pardi. For each step, the prime immediately at or below $u\ge m/2$ and the next $K-1$ gap starts are below the first larger record whenever $u+GK\le0.51m$. Induction on the gaps puts the $K$-th prime strictly above $u$ at or below $u+GK$. The Table 8 records are indexed by the left primes of the gaps. [Verified prime-gap table](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf#page=18)

| Range for $m$ | $G$ | First start of a gap above $G$ | Upper bound for $D_4$ |
|---|---:|---:|---:|
| $[2.4\cdot10^{10},4\cdot10^{10})$ | 382 | 20678048297 | 476019368 |
| $[4\cdot10^{10},4.9\cdot10^{10})$ | 394 | 25056082087 | 522400660 |
| $[4.9\cdot10^{10},7\cdot10^{10})$ | 456 | 127976334671 | 809510352 |
| $[7\cdot10^{10},10^{12})$ | 535 | 738832927927 | 1306698980 |
| $[10^{12},2e^{35})$ | 1200 | 80873624627234849 | 14715760800 |

Let $D_j=n_j-m$. If $D_j\le0.02m$, then $A_j\le j\,n_j^{D_j}$ and $\ln A_j/\ln(m/2)<1.031D_j+1$, since $\ln(2.04)<0.031\ln(m/2)$. Taking $K=\lceil1.031D_j\rceil+1$, the product of the first $K$ primes above $n_j/2$ exceeds $A_j$. If $n_j/2+GK\le0.51m$, one fails to divide $A_j$, and the valuation-one argument forces $D_{j+1}\le D_j+2GK$. Starting at $D_1=0$, iterate this bound three times to obtain the tabulated bounds. In each range all recurrence bounds stay below $0.02m$, so each proposed endpoint $n_j/2+GK=(m+D_j+2GK)/2$ stays below $0.51m$.

At the final step, $\ln A_4/m\le[\ln4+D_4\ln(1.02m)]/m<0.478$. With $D_4$ replaced by its uniform bound in each range, the expression decreases in $m$. At the five lower endpoints in order, one may bound $\ln(1.02m)$ by $24,25,25,25,28$, respectively. Johnston–Yang's Lemma 2.2 gives $|\vartheta(t)-t|<0.001t$ for $m/2\le t\le m$: $L^2e^{-L/2}/25$ decreases for $L>4$, is below $0.001$ at $L=\ln(1.2\cdot10^{10})$, and $m<2e^{35}<2.169\cdot10^{25}$. Consequently $[\vartheta(m)-\vartheta(n_4/2)]/m\ge0.999-1.001(0.51)>0.488$. Some prime in $(n_4/2,m]$ therefore fails to divide $A_4$ and has valuation one in the full sum, a contradiction. [Johnston–Yang, Lemma 2.2](https://arxiv.org/pdf/2204.01980)

### 2.4 Hybrid cutoff at $5\cdot10^8$

For $5\cdot10^8\le m<2.4\cdot10^{10}$, use Table 8 for the first two locks and Johnston–Yang's weighted prime estimate for the third. Put $C=0.525$, $W=\ln(1.05m)$, $L=\ln(m/2)$, and $E=L^2e^{-L/2}/25$. Lemma 2.2 gives $|\vartheta(t)-t|<Et$ for $m/2\le t\le m$, since $L>19$ and the relative error envelope decreases.

| Range for $m$ | $G$ | First start of a gap above $G$ | Upper bound $U$ for $D_3$ |
|---|---:|---:|---:|
| $[5\cdot10^8,7.3\cdot10^8)$ | 248 | 387096133 | 256928 |
| $[7.3\cdot10^8,8.3\cdot10^8)$ | 250 | 436273009 | 261000 |
| $[8.3\cdot10^8,2.4\cdot10^9)$ | 282 | 1294268491 | 332196 |
| $[2.4\cdot10^9,2.4\cdot10^{10})$ | 382 | 20678048297 | 608908 |

Each record start exceeds $Cm$ on its range. The first prime above $m/2$ gives $D_2\le 2G$. For the second lock, $\ln A_2\le\ln 2+D_2\ln(m+2G)$ and $\ln(m+2G)<1.04L$. Therefore $K=\lceil 1.04(2G)\rceil+1$ primes suffice as $\ln2<L$, giving $D_3\le U=2G+2GK$. In every row $U<0.05m$, which puts both proposed endpoints at most $Cm$.

Start the third interval at $n_3/2$ and give it length $H=D_3W+\ln3+2CEm$. Its proposed endpoint is at most $Cm$, since
$$
\delta(m)=\frac{(1+2W)U+2\ln 3}{m}+4CE<0.05 .
$$
The sum of the endpoint errors is strictly less than $2CEm$, so the prime weight exceeds $D_3W+\ln3\ge\ln A_3$. Hence $D_4/m\le\delta(m)$. At the last lock,
$$
\frac{\ln A_4}{m}\le\delta(m)W+\frac{\ln4}{m}<0.465,
\qquad
\frac{\vartheta(m)-\vartheta(n_4/2)}{m}>1-C-(1+C)E>0.473.
$$
Each row can be checked at its included lower endpoint. The positive terms of $\delta$ and $\delta W+\ln4/m$ decrease: $W^k/m$ decreases for $k\le2$ and $W>2$, and the logarithmic derivative of $EW$ with respect to $L$ is $2/L+1/W-1/2<0$. The final prime-weight lower bound increases as $E$ decreases. This excludes the entire hybrid range. Sections 2.2–2.3 cover the larger minima, so any powerful four-term sum has $m<5\cdot10^8$.

---

### 2.5 Büthe and six record-gap segments: $m<36{,}500{,}000$

It suffices by the preceding sections to exclude $36{,}500{,}000\le m<500{,}000{,}000$. For $18{,}250{,}000\le x\le500{,}000{,}000$ we use
$$
0.187\sqrt{x}<x-\vartheta(x)<1.93\sqrt{x}.
$$
Büthe (2018), (6.2), bounds $(x-\psi(x))/\sqrt{x}$ between $-0.80$ and $0.81$ for $100\le x\le5\cdot10^{10}$. Substituting these constants into Lemma 1, (6.4)–(6.5), gives the displayed envelope. The lemma applies on $[100^2,5\cdot10^{10}]$. In (6.4) the normalized corrections are positive multiples of $x^{-1/4}$, $x^{-1/6}$, $x^{-3/10}$, and $\ln(x)x^{-11/26}$, all decreasing on our range. The lower envelope in (6.5) increases. Büthe (2016) gives a symmetric logarithmic-error bound; here the two-sided deficit from the 2018 paper supplies the tighter interval bound. [Büthe (2018), (6.2) and Lemma 1](https://arxiv.org/pdf/1511.02032) · [Büthe (2016)](https://doi.org/10.1090/MCOM/3060)

| Range for $m$ | Maximal gap bound $G$ for the first lock | First left prime of a gap above $G$ |
|---|---:|---:|
| $[36{,}500{,}000,41{,}662{,}000)$ | 180 | 20,831,323 |
| $[41{,}662{,}000,94{,}652{,}000)$ | 210 | 47,326,693 |
| $[94{,}652{,}000,244{,}329{,}000)$ | 220 | 122,164,747 |
| $[244{,}329{,}000,379{,}390{,}000)$ | 222 | 189,695,659 |
| $[379{,}390{,}000,383{,}824{,}000)$ | 234 | 191,912,783 |
| $[383{,}824{,}000,500{,}000{,}000)$ | 248 | 387,096,133 |

Each row places $m/2+G$ strictly below the next record's left prime. The first prime strictly above $m/2$ is at most $m/2+G$ and witnesses the one-term prefix, so $D_2\le2G$. [Oliveira e Silva–Herzog–Pardi, Table 8](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf#page=18)

Set $C_2=0.501$, $C_3=0.515$, $W_j=\ln(2C_jm)$, and $B(C)=1.93\sqrt C-0.187/\sqrt2$. For $m/2\le u<v\le Cm$ the displayed envelope gives
$$
\vartheta(v)-\vartheta(u)>(v-u)-B(C)\sqrt m.
$$
Define $U_2=2G$ and
$$
U_{j+1}=(1+2W_j)U_j+2\ln j+2B(C_j)\sqrt m\qquad(j=2,3).
$$
On each row, $U_{j+1}/m<2C_j-1$. If $D_j\le U_j$, the proposed interval begins at $n_j/2$ and has length $U_jW_j+\ln j+B(C_j)\sqrt m$. Its upper endpoint is at most $(m+U_{j+1})/2<C_jm$. Also $U_j<U_{j+1}$, so $n_j<2C_jm$ and $\ln A_j\le U_jW_j+\ln j$. The interval therefore contains a usable prime, giving $D_{j+1}\le U_{j+1}$. This completes both locks without assuming an endpoint bound on an unproved $D_{j+1}$.

Finally $n_4<2C_3m$ and
$$
\frac{\ln A_4}{m}\le\frac{U_4W_3+\ln4}{m}<0.4842,
\qquad
\frac{\vartheta(m)-\vartheta(n_4/2)}{m}>1-C_3-\frac{B(1)}{\sqrt m}>0.4847.
$$
For each row, the bounds on $U_3/m$, $U_4/m$, and $(U_4W_3+\ln4)/m$ can be checked at its included lower endpoint. Upon expansion, their positive terms are products of at most three factors linear in $\ln m$, divided by $m$, or at most two such factors divided by $\sqrt m$. The factors have nonnegative constant terms in $\ln m$, and the terms decrease since $\ln m>6$. The prime-weight lower bound increases. The outward-rounded audit certifies the interval and weight inequalities in all six rows. This yields the unconditional cutoff $m<36{,}500{,}000$, with the paper proof at Tier 2 pending independent peer review.

---

## 3. Deterministic Four-, Five-, and Six-Term Sieves

### 3.1 Four-term minima and the computational closure

An [independent prime-product proof](FOUR_TERM_PRIME_PRODUCT.md) now gives the same cutoff at 1001 with a grouped integer computation and two analytic ranges. The original argument follows.

If a powerful sum of four distinct factorials has $5\le n_1\le1000$, then $n_1\in\{6,10,12,14,17\}$ from the initial sieve, and after refinement (`--refine-powerful`), $n_1\in\{6,10,14\}$. The [exact prefix sieve](../experiments/four_term_prefix_sieve.py) uses primes up to 2000, verified by trial division. At each prefix, if its sum has valuation one at a tested prime $p$, every completion must choose its next index below $2p$, because all later factorials from $2p$ onward are divisible by $p^2$. The sieve enumerates that full range. If no witness is found, the prefix is counted as unresolved. The sieve leaves 10,705 full quadruples and 54 triples without small-prime witnesses. The existing three-term certificates provide a verified valuation-one prime for each of those 54 triples, giving a fourth-index bound below $4\times10^{100}$ on every residual branch.

There are no perfect powers of any exponent in $5\le n_1\le1000$. For each of the 54 residual triples, write $c=n_1!+n_2!+n_3!$. The valuations $e=v_p(c)>0$ at the tested primes persist once $n_4\ge p(e+1)$. Their gcd is exactly two for every residual triple, leaving only squares beyond the common locking threshold. For each triple the sieve finds an odd prime $p$ for which $c/p^{v_p(c)}$ is a quadratic nonresidue modulo $p$, verified by Euler's criterion. This excludes squares for $n_4\ge p(v_p(c)+1)$. The sieve checks every fourth index below the combined threshold and the 10,705 residual full quadruples directly; none of these 10,903 tuples gives a perfect power.

The run `python -O experiments/four_term_prefix_sieve.py --refine-powerful` uses an additional prime-product gcd through $10^6$ and verifies each proposed witness by trial division and exact tests modulo $p$ and $p^2$, excluding 4,843 of the 10,705 complete quadruples as non-powerful and leaving minima $6,10,14$ (counts 4,748, 1,021, 93).

The normalized sieve extends the powerful-number exclusion to $1001\le n_1\le30000$, and the [compiled verifier](../experiments/four_term_prefix_sieve_fast.py) (NumPy/Numba) excludes every powerful sum of at most four terms with $30001\le n_1\le10^6$:

```text
python -O experiments/four_term_prefix_sieve.py --min-start 1001 --max-start 5000
python -O experiments/four_term_prefix_sieve.py --normalized --min-start 1001 --max-start 30000
python -O experiments/four_term_prefix_sieve_fast.py --min-start 30001 --max-start 1000000
```

An independent [standard C11 sieve](../experiments/four_term_prefix_sieve.c) repeats the normalized search from $1001$ and extends it through $2\cdot10^6$. It visited 16,140,643,006 prefixes over 1,999,000 minima, with zero unresolved branches. For each candidate prefix it uses a prime $m/2<p\le m$ and checks the Wilson-normalized sum modulo $p$. Its search tree includes every extension below the witness cutoff and stops with a nonzero exit status if any prefix lacks a witness. The [scan summary](../experiments/four_term_prefix_sieve_audit.json) is reproduced by

```sh
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic experiments/four_term_prefix_sieve.c -o /tmp/four_term_prefix_sieve
/tmp/four_term_prefix_sieve 1001 2000000
```

The OpenMP engine reproduces all 16,140,643,006 prefixes in the earlier audit at 1, 4, and 8 workers. It retains increasing witness-prime order for every choice of a cutoff. Each worker builds cached Wilson residues with a batch inverse. At a third prefix, it counts every eligible fourth index once and searches for further witnesses only at indices whose normalized residue cancels that prefix modulo its witness prime. Those indices are retrieved by an exact residue lookup. Thus batched counts include individually witnessed leaves and the original prefix count is preserved. A missing witness prints the prefix, stops the work, and exits nonzero.

Eight cloud workers exhausted every $2{,}000{,}001\le m\le36{,}499{,}999$ with zero unresolved prefixes. The independent executions by eight contiguous ranges and by one invocation of the same engine agree on 34,499,999 minima and 601,566,033,064 prefixes. Their boundaries and benchmark results are in the [OpenMP audit JSON](../experiments/four_term_openmp_audit.json). Combining this Tier 3 scan, the earlier scan through $2\cdot10^6$, and the Tier 2 cutoff in §2.5 excludes every four-term powerful sum with $m\ge1001$. The direct power checks also exclude perfect powers for $5\le m\le1000$. The residual powerful cases at small minima are described above and in §5.

To replay the entire finite interval in Windows PowerShell with GCC and OpenMP, use the following command. The executable and result go to the system temporary directory. A machine without OpenMP can compile without the -fopenmp flag and use the same arguments for a one-worker run. The per-million progress reports count completed minima across dynamically scheduled blocks.

```powershell
Set-Location -LiteralPath 'H:\天数计划\erdos-1108-release'; $exe = Join-Path ([IO.Path]::GetTempPath()) ('erdos1108-four-term-' + $PID + '.exe'); $out = Join-Path ([IO.Path]::GetTempPath()) ('erdos1108-four-term-' + $PID + '.json'); gcc -std=c11 -O3 -march=native -fopenmp experiments/four_term_prefix_sieve.c -o $exe; if ($LASTEXITCODE -ne 0) { throw 'Compilation failed' }; & $exe --min-start 2000001 --max-start 36499999 --threads 24 --json-out $out; if ($LASTEXITCODE -ne 0) { throw 'Scan failed' }; Write-Output $out
```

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

Write $P(Y)$ for the number of minima at most $Y$ excluded by a valuation-one witness for every completion. For the nonexceptional primes, $D<p$ and $m\ge p$ throughout these windows for sufficiently large $X$, so the Wilson calculation applies even without the sufficient condition $p>3d!$. Writing $g_i=p_{i+1}-p_i$, in each disjoint interval $[2p_i,2p_{i+1}-1]$ the last $\min(2g_i,D+1)$ minima lie in the window of $p_{i+1}$ (minus at most one $d=1$ position). Removing exceptional right endpoints and small primes gives
$$
\frac{P(2X)}{2X}\ge\frac{1}{X}\sum_{p_i\le X}\min\!\left(g_i,\frac{D+1}{2}\right)-o(1).
$$
The losses are at most $D+1$ for each discarded right endpoint and for the boundary at $X$, plus one per prime for $d=1$, hence $o(X)$. With $B=3.454$ in the Hardy–Littlewood normalization ($\sum_{1\le h\le T}\mathfrak{S}_{\mathrm{HL}}(2h)\sim 2T$, so $\sum_{2h\le \lambda\ln X}\mathfrak{S}_{\mathrm{HL}}(2h)\sim \lambda\ln X$), the Fouvry–Grupp upper bound counts at most $(B\lambda + o(1))X/\ln X$ gaps $g_i \le \lambda\ln X$, giving the lower bound $(\ln X/X)\#\{p_i\le X : g_i > \lambda\ln X\} \ge 1 - B\lambda - o(1)$ for $0<\lambda<1/B$. For the normalization, expand the product over odd squarefree divisors $d\mid h$. Its mean is $\prod_{p>2}(1+1/[p(p-2)])=1/C_2$, where $C_2=\prod_{p>2}(1-1/(p-1)^2)$. The convergent product bounds the divisor expansion and justifies passing to the mean. With the $2C_2$ prefactor in the cited pair estimate this gives mean $2$ over $h$. Taking $c > 2/B$ (e.g., $c = 1 < 1/\ln 2$) and applying Fatou's lemma yields
$$
\liminf_{Y\to\infty}\frac{P(Y)}{Y}\ge\int_0^{1/B}(1-B\lambda)\,d\lambda=\frac{1}{2B}=\frac{1}{6.908}>0.1447.
$$
For a $B=1$ normalization check with $c=1$, the integrated bound is $3/8$, below the Poisson benchmark $1-e^{-1/2}$. The pointwise check is $1-\lambda\le e^{-\lambda}$. The Cauchy–Schwarz window bound in [Draft PR #8](https://github.com/cndoin/erdos-1108-certs/pull/8) is stronger for $B=3.454$, with $1/(2\ln2+3.454)>0.20659$ (approximately $0.2066$). [Bazzanella–Languasco–Zaccagnini, Eq. (2) and Lemma 2](https://www.ams.org/tran/2010-362-05/S0002-9947-09-05009-0/S0002-9947-09-05009-0.pdf)

---

## 5. Small-Minimum Four-Term Branches ($n_1 \in \{1, 2, 3, 4\}$)

### 5.1 Four-term perfect powers starting at 2, 3, or 4

Write the third and fourth indices as $a<b$. For a powerful sum with smallest index 2 the next index must be 3; with smallest index 3 every sum has $v_2 = 1$; with smallest index 4 the next index must be 5.
- For $(2,3)$: $a=4$ allows only exponent 5 when $b\ge8$; $a=5$ allows only exponent 7 when $b\ge10$; $a=6$ is excluded even for powerful numbers ($v_7(728)=1 \implies b < 14$, verified); $a\ge 7$ leaves only cubes.
- For $(4,5)$: $a=6$ locks $(v_2,v_3)=(5,3)$ when $b\ge9$; $a=7$ locks $(v_2,v_3)=(6,4)$ for $b\ge12$, leaving only squares ($5184+b!=y^2$); $a=8$ is excluded for squares when $b\ge11$ ($40464 \equiv 6 \pmod{11}$); $a\ge9$ leaves only squares since the exponent divides $4$. The uncovered short ranges are checked exactly in the audit.
- **Fifth- and seventh-power tails ($32+n!=y^5$, $128+n!=y^7$):** Empty for $n\ge8$ and $n\ge10$, respectively. See the proof below.
- **Cube branch $8+a!+b!=y^3$ ($7\le a\le 10^6$, arbitrary $b>a$):** Excluded via `python -O experiments/four_term_cube_sieve.py --max-index 1000000` (999,994 third indices and 32,846,201 finite pairs).
- **Square branch $144+a!+b!=y^2$ ($9\le a\le 10^6$, arbitrary $b>a$, plus $5184+b!=y^2$ through $10^6$):** Excluded via `--square` and `--square-tail` modes of `experiments/four_term_cube_sieve.py`.
- **Span lower bound after $(2,3)$:** For any nonempty $S$ with $a=\min S\ge6$, $b=\max S$, if $8+\sum_{j\in S}j!=y^3$ then $b>1.4a$ for $a\ge e^{52}$, and $b>ca$ for any fixed $1\le c<3/2$ and large $a$.
- **Wilson + Chebotarev families:** $a=p-1, p-2$ exclude $(2/3+o(1))\pi(X)$ third indices $a\le X$ for $8+a!+b!=y^3$; $a=p-1$ excludes $(1/2+o(1))\pi(X)$ third indices for $144+a!+b!=y^2$.

**Proof of the two odd power tail exclusions.** For $q\in\{5,7\}$ put $z=y/2$, an integer since $y^q=2^q+n!$ is even. In the claimed ranges $2^q\mid n!$. For primes $p\ne q$ with $p\not\equiv1\pmod q$, the $q$-power map on nonzero residues is injective. Thus $p\mid z^q-1$ implies $z\equiv1\pmod p$. The cofactor $1+z+\cdots+z^{q-1}\equiv q\pmod p$ is a unit, giving $v_p(z-1)=v_p(n!)-q\,\mathbf 1_{p=2}$ for these primes, including when the right side is zero.

Let $T_q(t)$ sum $\ln p$ over these primes through $t$. BMOR Corollary 1.7 gives $T_q(t)>(q-2)(1/(q-1)-0.40/\ln(1000))t>t/2$ for $t\ge1000$, by summing the $q-2$ reduced residue classes other than $1$. The stronger per-class slopes $0.24$ for $q=5$ and $0.16$ for $q=7$ follow from the corollary's $0.024$ bound for $t\ge10^6$. They cannot be extended to $t\ge1000$ in every class. Trial division gives counterexamples at $(q,a,t)=(5,4,1008)$ and $(7,2,1282)$, and certifies $T_q(1000)<1000$ and $\sum_{p\le1000,\ p\ \mathrm{eligible}}\ln p/p>4$.

For $n\ge1000$, let $J=\lfloor n/1000\rfloor$. Counting just the first floor in Legendre's formula, the primes at most 1000 contribute more than $4n-T_q(1000)$ and the remaining ones contribute at least $\sum_{j\le J}(T_q(n/j)-T_q(1000))$. As $\sum_{j\le J}1/j\ge\ln(J+1)>\ln(n/1000)$, the combined bound gives
$$
\ln(z-1)>n\left(2+\tfrac12\ln(n/1000)\right)-q\ln2>\frac{n\ln n}{q}.
$$
The second inequality holds at $n=1000$ and its margin after division by $n$ increases. But $(z-1)^q<z^q-1=n!/2^q$ yields the reverse upper bound. Exact integer roots cover $8\le n<1000$ and $10\le n<1000$ respectively. [Bennett–Martin–O’Bryant–Rechnitzer, Corollary 1.7](https://arxiv.org/abs/1802.00085)

### 5.2 Uniform span bound after $1!$ for odd perfect powers

For every real $1\le c<3/2$, there is an $a_0(c)$ such that if $S$ is a nonempty finite set of indices with $a=\min S\ge a_0(c)$ and $b=\max S$, and $1+\sum_{j\in S}j!=y^q$ for odd $q\ge3$, then $b>ca$. It suffices to prove this for odd prime $q$, since any odd proper power can be written with a prime exponent.

Suppose $b\le ca$. Then $(y-1)^q< y^q-1\le b\,b!$, so $q\ln(y-1)<(b+1)\ln b$. Also $a!\mid y^q-1$ and $y$ is odd, giving $v_2(a!)\ln2\le\ln(y-1)$ as in the preceding proof. Since $v_2(a!)=a-O(\ln a)$ and $c/\ln2<3$, we get $q\le3\ln a$ for all sufficiently large $a$.

Let $T_q(t)$ sum $\ln p$ over $p\le t$ with $p\ne q$ and $p\not\equiv1\pmod q$. The same injectivity and unit cofactor show
$$
\ln(y-1)\ge\sum_{p\le a,\ p\ \mathrm{eligible}}\left\lfloor\frac{a}{p}\right\rfloor\ln p
=\sum_{j\le a}T_q(a/j).
$$
For $q=3,5,7$, the prime number theorem in progressions gives $T_q(t)/t\to(q-2)/(q-1)$. Summing over $j\le a/T$ for a fixed sufficiently large $T$ gives a lower bound $( (q-2)/(q-1)-\varepsilon)a\ln a-O_{q,\varepsilon}(a)$. Choose $\varepsilon$ so that this coefficient exceeds $c/q$. This includes $q=3$, where the limiting coefficient is $1/2$.

For primes $11\le q\le3\ln a$ and $\sqrt a\le t\le a$, $\ln(t/q)\ge\frac12\ln t$ for large $a$, uniformly in $q$. The Montgomery–Vaughan Brun–Titchmarsh inequality, applied to $(0,t]$ (or by letting the left endpoint tend to zero), gives
$$
\vartheta(t;q,1)\le \ln t\,\pi(t;q,1)
\le\frac{2t\ln t}{(q-1)\ln(t/q)}\le 0.4t .
$$
The ordinary prime number theorem gives $\vartheta(t)>0.99t$ on the same range for large $a$, and $\ln q=o(t)$ uniformly. Removing also the prime $q$ therefore gives $T_q(t)>0.49t$. Sum over $j\le\lfloor\sqrt a\rfloor$ to obtain $\ln(y-1)>0.245a\ln a$, whereas the upper bound is $(c/q+o(1))a\ln a$, with $c/q<3/22$. This contradiction is uniform in $q$ and $|S|$. [Montgomery–Vaughan, Theorem 2](https://doi.org/10.1112/S0025579300004708)

### 5.3 Four-term squares starting at 1

The verifier `experiments/four_term_one_square_sieve.py` treats $1+a!+b!+c!=y^2$ for $2\le a\le1000$ ($b$ unbounded for $a\notin\{4,5,7\}$, $b\le 10{,}000$ for $a\in\{4,5,7\}$), checking 503,134 finite candidates with exact integer square roots. The only closed-branch square is $1+4!+8!+9!=635^2$, leaving the two square-prefix tails $9+c!=y^2$ (unique solution $c=6$, $27^2$, verified through $10^6$) and $841+c!=y^2$ (no solution through $10^6$). Moreover, for any $n\ge 11$, at most one of $n!+\{1,9,144,841,5184\}$ can be a square.

---

## 6. Conditional $abc$ Finiteness Strengthening ($k \ge r - 1$ for $n_1 \ge 2$)

Extending [docs/STAGE4_ABC_AND_OPEN_FRONTIER.md](STAGE4_ABC_AND_OPEN_FRONTIER.md) Theorem 2.1: for $n_1 \ge 2$ and fixed $r \ge 3$, Bertrand's postulate on $n_1$ also bounds $n_2 < 2p = O_r(1)$ (treating $n_1=2,3$ with $p=2$), so $N - O_r(1)$ is covered by at most $r - 2$ adjacent gaps from $n_2$ onward. Conditional on the $abc$ conjecture:
1. For each fixed $r \ge 3$ with $n_1 \ge 2$, only finitely many $r$-term factorial sums are perfect powers of any exponent $k \ge r - 1$ (covering all four-term $k \ge 3$ in that regime).
2. For any fixed nonempty prefix followed by exactly two indices $a < b$, an infinite sequence of powerful sums must satisfy $a/b \to 1/2$ (applying in particular to $8 + a! + b!$ and $144 + a! + b!$). For a fixed prefix with last index $u$, apply the Stage 4 gap theorem with $\kappa=2$ to $a-u$ and $b-a$, with $N=b$, and let the positive gap slack tend to zero. The two gap bounds give the two sides of the limit.
