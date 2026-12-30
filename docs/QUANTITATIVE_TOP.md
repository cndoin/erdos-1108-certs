# Quantitative uniqueness from the high digits

**Paper proof for review.** We quantify the [square-class and rational-power separation theorem](TOP_DIGITS.md). The high interval can shrink with $N$. With a gap below the highest term we also allow the number of terms to grow. All logs are natural.

* For fixed $s\ge1$ put $\gamma_s=1/(2(4s+4)^s)$. For all sufficiently large $N$, no two different sets of at most $s$ positive indices with common maximum $N$ that agree on the indices above
$$
                        N-N/(\log N)^{\gamma_s}
$$
can have a ratio of factorial sums equal to a rational perfect power of any exponent at least two.
* Fix $0<g\le1/2$. If all indices below $N$ are at most $(1-g)N$, the same separation holds with up to
$$
                   \frac{\log\log N}{5\log\lceil10^6/g^2\rceil}
$$
terms per set for all sufficiently large $N$. In particular at most one of these sums can lie in any specified square class.

The proof uses simultaneous rational approximation to distinguish integer degrees in a polynomial identity. Working directly with the degrees equal to the indices would leave insufficient separation between successive weights.

## 1. A uniform gap criterion

Let $g=g(N)\in(0,1/2]$ and $s=s(N)\ge1$ be an integer. Put
$$
             Q=\lceil10^6/g^2\rceil,\qquad Q^{2s+1}\le\sqrt{\log N}.        \tag{1}
$$
Take two distinct sets as above of size at most $s$ with maximum $N$. Assume they consist of a shared top group with all indices at least $(1-Q^{-2s-1})N$ and remaining terms with all indices at most $(1-g)N$. Write the sums as $A+U,A+V$ with $A$ the factorial sum of the top group. We prove separation under (1) uniformly as $N\to\infty$.

Let $H=\log(N!)$. For $1\le i\le N$,
$$
                 |\log(i!)-(i/N)H|\le O(N)                     \tag{2}
$$
uniformly by Stirling. Thus $\max(U,V)\le\exp((1-g/2)H)$ for large $N$, since $s=O(\log\log N)$ and $g\log N\to\infty$. We have $N!\le A$ and both complete sums are at most $2N!$.

Suppose after swapping the sets that $(A+V)/(A+U)=(u/v)^k>1$ for coprime positive integers $u,v$ and $k\ge2$. The difference from 1 is at least $(2N!)^{-1/k}$ since $v^k\mid A+U$, and at most $\exp(-gH/2)$ by (2). Therefore $k\le3/g$ for large $N$. Set $L=\lceil8/g\rceil$ and $D=k(L+1)\le30/g^2$.

## 2. Degree grid and common divisors

Approximate the ratios $i/N$ of the at most $2s$ remaining indices simultaneously. There are integers $1\le q\le Q^{2s}$ and $d_i$ with
$$
                       |i/N-d_i/q|\le1/(qQ).
$$
Indeed divide the unit cube in dimension $r$ equal to the number of such indices into $Q^r$ congruent boxes and take differences of two of the $Q^r+1$ vectors of fractional parts of multiples from 0 to $Q^r$. Assign degree $q$ to each top term. Their error is also at most $1/(qQ)$ by hypothesis. All other degrees are nonnegative and strictly less than $q$ since $Q>1/g$.

For every product of at most $D$ factorials of total assigned degree $j$, (2) gives
$$
                 \log(\text{product})\le(j/q+D/(qQ))H+O(DN).
$$
For each $j\ge0$, all products with at most $D$ factors and degree at least $j$ have a common positive integer divisor with log at least
$$
                        (j/q-D/(qQ))H-O((D+1)N).               \tag{3}
$$
To see this, for every prime $p\le N$ we have
$$
              v_p(i!)\ge(i/N)v_p(N!)-1-N/(p(p-1)).
$$
This follows from $v_p(i!)\ge i/p-1$ and $v_p(N!)\le N/(p-1)$. Add the inequalities, replace the actual weight by its lower bound, take floors and truncate at zero to obtain fixed exponents depending only on $j,N,q,Q,D$. Summing the losses against $\log p$ costs $O((D+1)N)$ by Chebyshev and convergence of $\sum_{m\ge2}(\log m)/(m(m-1))$.

These estimates separate degrees $j-1$ and $j$ even with coefficients. Indeed $D/Q\le 3\cdot10^{-5}$ and $qQ\le\sqrt{\log N}$. Hence $(D+1)N=o(H/q)$ and a nonzero integral sum of monomials in degrees at least $j$ exceeds in absolute value any sum of degrees at most $j-1$ with log total absolute coefficient mass $o(H/q)$. The same assertion holds after clearing a common denominator with log size $o(H/q)$.

## 3. Forcing an exact polynomial identity

As in [the ratio argument](TOP_DIGITS.md#4-extension-to-every-rational-perfect-power-ratio), the number $W=(A+U)u/v$ is integral. Expand
$$
 WA^L=\sum_{i+j\le L}\binom{1-1/k}{i}\binom{1/k}{j}A^{L+1-i-j} U^i V^j
                     + \mathcal E .
$$
All binomial coefficients here and in the tail have absolute value at most 1, uniformly in $k$. Thus the remainder is at most
$$
       O(L+2) A^{L+1}\exp(-(L+1)gH/2)\le\exp((L-2)H)
$$
eventually. The first bound uses the sum of the geometric tail with $d+1$ choices in each total degree $d$, and the second uses $A\le 2N!$.

Expand the factorial sums and keep precisely the monomials of assigned degree at least $Lq$, giving $P$. A common denominator of the truncated expansion divides $k^L L!$ since $i+j\le L$. Its total absolute coefficient mass before clearing is at most $(L+1)^2(2s)^{L+1}$. After taking $k$-th powers and clearing denominators, the log cost, including the sums on the other side below, is $O(D\log(2Ds))=o(H/q)$ by (1).

The cleared difference $WA^L-P$ is divisible by the common divisor of (3) at $j=Lq$, because $A^L$ has degree $Lq$. Its absolute value is bounded by the discarded lower-degree terms and the smaller Taylor remainder. By Section 2 it vanishes. Now
$$
                         P^k=A^{kL}(A+U)^{k-1}(A+V).
$$
Every term uses at most $D$ factorials. Compare the highest assigned degree on the two sides after clearing denominators. If that degree did not cancel exactly, its common divisor (3) would exceed the sum of all lower terms. Remove that degree and repeat. This proves equality at every assigned degree, even though their number varies.

Substitute $i!t^{d_i}$ for each factorial. The top group becomes $At^q$. Divide the rescaled $P$ by $(At^q)^L$ and reverse in degree $q$. The result is an integral polynomial $h$ by the denominator argument in [the top-digit proof](TOP_DIGITS.md). Define
$$
 f=\sum_{i\in S}i!t^{q-d_i},\qquad g_1=\sum_{i\in T}i!t^{q-d_i}.
$$
Then $h^k=f^{k-1}g_1$ and we choose the sign with $h(0)=A$. The first nonzero coefficient $B$ of $g_1-f$ is a signed sum of at most $2s$ factorials with distinct indices at most $(1-g)N$. It is nonzero by factorial dominance. The [coefficient obstruction proved in Lean](../spectral/TopCoefficient.lean) gives
$$
                             2k A\mid(k-1)B^2 .                 \tag{4}
$$

## 4. Uniform signed prefix bound

Let $n$ be the smallest index in the top group. Every prime up to $n$ not dividing $k-1$ divides $B$ by (4) and $n!\mid A$. List the indices in $B$ as $m_1<\cdots<m_r$ and put $m_{r+1}=n$, $D_j=m_j-m_1$. The same signed prefix argument as in [Section 1 of the top-digit proof](TOP_DIGITS.md#1-a-signed-factorial-sum-misses-a-prime) gives
$$
           \vartheta(m_{j+1})-\vartheta(m_1)
                \le \log r+D_j\log n+\log(k-1).
$$
For any interval in $[0,n]$ of length $H'\ge n^{7/10}$, the sum of log primes in it is at least $H'/4$ for large $n$. Apply [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3) to the final half of the interval. Its left endpoint lies between $H'/2$ and $n$ and the half-length exceeds the required power $17/30+1/100$ of that endpoint.

In either length regime this yields
$$
       D_{j+1}\le n^{7/10}+4\big(\log r+D_j\log n+\log(k-1)\big).
$$
Since $r\le2s=O(\log\log N)$, $k\le3/g$ and $n\sim N$ whenever $Q^{2s+1}\to\infty$ (always $n\asymp N$), iteration from zero gives $D_{r+1}\le N^{7/10+o(1)}$. But $n-m_1\ge (g-Q^{-2s-1})N\ge gN/2=N^{1-o(1)}$ by (1), a contradiction. The uniform criterion follows.

## 5. Applying the criterion

For fixed $g$ and top group $\{N\}$, the stated bound on $s$ gives $(2s+1)\log Q\le(2/5)\log\log N+\log Q\le(1/2)\log\log N$ eventually. This proves the second result.

For fixed $s$ put $E=4s+4$, $g_0=(\log N)^{-1/(2E^s)}$ and $g_{j+1}=(g_j/10^4)^E$. Assume the two sets agree for indices $i$ with $1-i/N<g_0$. Among the $s$ disjoint intervals
$$
                    (g_{j+1},g_j),\qquad 0\le j<s,
$$
one contains no value of $1-i/N$ from either set. All indices meeting these intervals would be common and there are at most $s-1$ below the top. For such a $j$ use $g=g_j$. All indices with deficit at most $g_{j+1}$ are shared. Also $g_{j+1}\le Q^{-2s-1}$ since $Q\le 2\cdot10^6/g_j^2$.

Finally $g_j^{-1}=O_s((\log N)^{1/(2E)})$ for $j\le s-1$, so $Q^{2s+1}=O_s((\log N)^{(2s+1)/E})\le\sqrt{\log N}$ eventually. Thus the criterion applies. This proves the first assertion. The exponents here are deliberately conservative and no numerical threshold for $N$ is claimed.

## Verification scope

[DegreeGrid.lean](../spectral/DegreeGrid.lean) proves the simultaneous approximation (in the integral form $Q|qx_i-d_iN|<N$), the separation of degree sums, and polynomial equality under the stated divisor and size conditions. [TopCoefficient.lean](../spectral/TopCoefficient.lean) verifies the obstruction (4). The asymptotic estimates, construction of the polynomials and deductions about factorial sets are paper arguments.

Run `python -B -S -O experiments/degree_grid_controls.py` for 81,140 exact approximation checks. Among 408 small degree cuts in the monomial tests, 330 have strict separation. These include every test at grid spacing 192. The tests deliberately include smaller spacings at which the sufficient inequality fails.
