# Joint cancellation of factorial valuations on specified progressions

**Analytic proof for review.** This is an elementary estimate for a growing list of prime bases. The frequencies used here stay away from integers. We do not need equidistribution at every nontrivial frequency of a growing modulus. For the background on fixed-base digit correlations see [the earlier paper, Section 3](../paper_v3/erdos1108_v3.tex). The proof below uses a Fourier bound for the actual positional weights, followed by a split at the carry in a short block of digits.

## 1. Uniform statement

Put $L=\log X$, $Z=L^{1/3}/100$, $k=\lfloor Z/100\rfloor$, and $e(t)=\exp(2\pi\mathrm i t)$. Let $p_1,\ldots,p_k$ be distinct primes in $(\exp Z,\exp(2Z)]$, $P=\prod_i p_i$, and prescribe **any one** residue class $m\equiv a\bmod P$. Take real $\theta_i$ with $\|\theta_i\|\ge1/3$ for at least one $i$, where the norm denotes distance to the nearest integer. For all sufficiently large $X$,
$$
 \left|\mathbb E_{\substack{X\le m<2X\\m\equiv a\bmod P}}
 e\left(\sum_{i=1}^k\theta_i v_{p_i}(m!)\right)\right|
                \le \exp(-10Z).                                        \tag{1}
$$
The average is normalized by the size of the progression in the interval. The threshold is absolute. When some $\theta_i=0$, keep its congruence and its factor of $P$.

## 2. Cancellation for one block

For a prime $p\ge3$ let $W_p(n)=n+v_p(n!)$. In base $p$, Legendre's formula gives
$$
 W_p(n)=\sum_{j\ge0}d_j(n)w_j,\qquad
 w_0=1,\quad w_{j+1}=p w_j+1 .
$$
Here $d_j$ denotes the digit in position $j$ with the units at $j=0$. Write $f(n)=e(\theta W_p(n))$ for $\|\theta\|\ge1/3$. For $B=p^\ell$ and all real $\alpha$ we claim
$$
 \left|B^{-1}\sum_{0\le t<B} f(t)e(\alpha t)\right|
                     \le \lambda_\ell:=(99/100)^{\lfloor\ell/2\rfloor}. \tag{2}
$$
The left side factors into the absolute values of normalized digit sums $p^{-1}\sum_{d=0}^{p-1}e(dz_j)$, with $z_j=\theta w_j+\alpha p^j$. Since $z_{j+1}-p z_j=\theta$, in each disjoint pair at least one distance is $\ge1/(4p)$. Otherwise $\|\theta\|<(p+1)/(4p)\le1/3$.

For $\|z\|\ge1/p$ the normalized digit sum has modulus at most $1/(2p\|z\|)\le1/2$ by the geometric series. For $1/(4p)\le\|z\|<1/p$, pair the first $\lfloor p/2\rfloor$ terms with the next $\lfloor p/2\rfloor$. The phase difference in turns has distance in $[1/12,1/2]$. At least two thirds of all terms are paired, so the normalized modulus is at most $1-\tfrac23(1-\cos(\pi/12))<99/100$. Multiplying proves (2).

For $0\le u<B$ put
$$
 C_B(u)=B^{-1}\sum_{0\le t<B-u} f(t+u)\overline{f(t)},\qquad C_B(B)=0 .
$$
Parseval for the trigonometric polynomial in (2) gives
$$
         \frac1B\sum_{u=0}^{B-1}|C_B(u)|^2\le\lambda_\ell^2.             \tag{3}
$$
Indeed its squared modulus has Fourier coefficients $C_B(u)/B$ for nonnegative $u$ and its mean is $1/B$. Its fourth moment is at most $\lambda_\ell^2/B$. Using a continuous frequency here keeps the aperiodic correlations separate.

Let $M=p^b$ with $b\ge\ell$. For $0\le d<M$, put $u=d\bmod B$. Then
$$
    |C_M(d)|\le |C_B(u)|+|C_B(B-u)| .                                   \tag{4}
$$
To see this write $t=Bv+s$ and $d=Bw+u$. The positional formula gives $f(t)=f(s)f(Bv)$. When $s+u<B$, the high part moves by $w$ and its allowed range depends only on $w$. Otherwise it moves by $w+1$. Each normalized high-part correlation has modulus at most one. The two low-part correlations are $C_B(u)$ and $\overline{C_B(B-u)}$. This proves (4) without any periodicity requirement on the weights.

## 3. Conditioning, differencing and independent residues

Write the progression as $m=m_0+Pj$ with $m_0$ its first member and $0\le j<J$, $J=X/P+O(1)$. For each base $p_i$, put $c_i=\lfloor m_0/p_i\rfloor$, $s_i=P/p_i$. The units digit is fixed. Legendre's formula gives exactly
$$
             v_{p_i}(m!)=W_{p_i}(c_i+s_i j),\qquad p_i\nmid s_i.
$$
Write $g(j)$ for the exponential in (1), a product of functions $f_i(c_i+s_i j)$ defined as above with the individual frequencies, including the unrestricted ones. Take
$$
   R=\lfloor e^{L/(8k)}\rfloor,\qquad
   M_i=p_i^{\lfloor L/(4k\log p_i)\rfloor},\qquad M_*=\prod_i M_i .
$$
We have $P\le e^{2kZ}$, $M_*\le X^{1/4}$ and $M_i\ge\exp(L/(4k)-2Z)$. Thus $R<J$ and $s_i R<M_i$ eventually. For $1\le r<R$ use the correlation
$$
         D(r)=J^{-1}\sum_{j=0}^{J-1-r}g(j+r)\overline{g(j)} .
$$
For each $i$ replace its factor by the correlation on the low digits modulo $M_i$, set to zero where adding $s_i r$ produces a carry out of those digits. On the other residues the replacement is exact because the high digits cancel. The proportion of discarded residues per complete period is $s_i r/M_i$, since $s_i$ is a unit modulo $M_i$. Averaging over one joint period $M_*$ gives independent uniform residues by the Chinese remainder theorem. Trimming an incomplete period and the $r$ endpoints, or counting each discarded set separately, gives
$$
 D(r)=\prod_i C_{M_i}^{(i)}(s_i r)
       + O\left(\frac{R+(k+1)M_*}{J}+\sum_i\frac{s_iR}{M_i}\right),         \tag{5}
$$
where the superscript specifies $f_i$. The error is $\ll e^{-100Z}$ for large $X$, since $2kZ+2Z-L/(8k)\le -Z^2$.

Choose one active base $p=p_i$ with $\|\theta_i\|\ge1/3$ and set $\ell=\lfloor L/(16k\log p)\rfloor$, $B=p^\ell$. In (5) bound all other factors by one. Apply (4) to the active one. As $r$ runs over a block of $B$ consecutive integers, $s_i r\bmod B$ runs through the whole range. By (3) and Cauchy–Schwarz we obtain
$$
 \frac1R\sum_{1\le r<R}|D(r)|\le 2\lambda_\ell+O(B/R+e^{-100Z}).
$$
The shorter block $B$ is essential here. It avoids paying for the size of $s_i$ when averaging along the progression. We have $\ell\ge 10^6 Z$ eventually from $L=10^6 Z^3$, $k\le Z/100$ and $\log p\le2Z$. Also $B/R\ll e^{-L/(16k)}$.

Finally extend $g$ by zero outside $[0,J)$ and apply Cauchy–Schwarz to sums of $R$ consecutive shifts. This gives
$$
 \left|J^{-1}\sum_{j=0}^{J-1}g(j)\right|^2
 \le(1+R/J)\left(R^{-1}+\frac2R\sum_{1\le r<R}|D(r)|\right).
$$
The stated constants give (1) with room to spare. In particular there is no dependence on a denominator of a frequency. The result is an analytic estimate, with no machine-checked asymptotic threshold.

Run `python -B -S -O experiments/digit_correlations.py` for exact comparisons of integer difference histograms in (4) and the complete-period calculation in (5). The checks include the fixed units digit, truncated high carries and the two low-digit shifts.
