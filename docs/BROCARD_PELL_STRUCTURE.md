# Structural Analysis of Scaled Brocard–Ramanujan Tails ($144 + n! = y^2$ and $n! = C a(a + 1)$)

> 未审阅草稿：不得引用，不得并入 main，直到有独立审阅记录。

> **Review & Evidence Tier Status:** The Lean 4 algebraic equivalence `Erdos1108.shifted_brocard_reduction_144` (Tier 1) and the deterministic sieve through $n \le 2 \times 10^8$ / `pell_partition_sieve.py` (Tier 3) are machine-verified. The analytic propositions below (polylogarithmic solution count $O_C((\ln 2X)^3)$, weighted factorial valuation distribution via Vaughan's identity, Pell index restriction $j \in \{1, 2\}$, small norm obstructions via Thorner–Zaman, and quadratic-reciprocity Rédéi rank bounds) are **Tier 2 paper drafts, pending independent peer review**.

**Author:** Dezhao Lin (`lindz8866@gmail.com`, ORCID: [0009-0000-5056-1082](https://orcid.org/0009-0000-5056-1082))  
**Repository:** [cndoin/erdos-1108-certs](https://github.com/cndoin/erdos-1108-certs)  
**Companion Density Proof:** [docs/G1_POSITIVE_DENSITY_PROOF.md](G1_POSITIVE_DENSITY_PROOF.md)

---
## 4. Structural Companion Result: Scaled-Brocard Equivalence of $144 + n! = y^2$

In the same Lean 4 module (`Erdos1108.shifted_brocard_reduction_144`), we machine-check that for every $n \ge 9$, the sole remaining $r = 3, n_1 \ge 2$ perfect-power tail $4! + 5! + n! = 144 + n! = y^2$ is **algebraically equivalent** to the scaled Brocard–Ramanujan consecutive-product equation
$$
|y| = 12(2a + 1), \qquad a(a + 1) = \frac{n!}{576},
$$
Brocard's equation $1+n!=y^2$ for $n\ge4$ has the analogous form $a(a+1)=n!/4$.

### A restriction on both consecutive factors

Suppose $n\ge10^6$ and $a(a+1)=n!/576$. Each of $a$ and $a+1$ has a prime divisor $p$ with exponent strictly greater than $\sqrt n/4$. The two primes are distinct and each is less than $1+4\sqrt n$.

To prove the claim, put $E=\lfloor\sqrt n/4\rfloor$. If $u\in\{a,a+1\}$ has every prime exponent at most $E$, then $u\mid n!$ and Legendre's formula gives $v_p(n!)\le n/(p-1)$. Writing $\vartheta(x)=\sum_{p\le x}\ln p$ and $H_E=\sum_{j=1}^{E}1/j$, we obtain
$$
\ln u
\le \sum_{p\le n}\min(E,v_p(n!))\ln p
\le \sum_{j=1}^{E}\vartheta(n/j+1).
$$
For every term in this last sum, $\ln(n/j+1)\ge L=\ln(4\sqrt n)>8$. Dusart's Theorem 4.2 gives $\vartheta(t)\le t(1+151.3/(\ln t)^4)$. Therefore
$$
\frac{\ln u}{n}
\le \left(1+\frac{151.3}{L^4}\right)(H_E+E/n).
$$
Here $E\ge250$, $H_E\le\ln E+\gamma+1/(2E)<\tfrac12\ln n-\ln4+0.58<L$, and $E/n\le1/4000$. Using $L>8$ gives
$$
\frac{\ln u}{n}
<\tfrac12\ln n-\ln4+0.58+\frac{151.3}{8^3}
  +\frac{1+151.3/8^4}{4000}
<\tfrac12\ln n-0.510.
$$
The harmonic bound follows by applying the trapezoid rule to the convex function $1/t$ on each unit interval in the telescoping expression for $H_E-\ln E-\gamma$. For the numerical constant, $\gamma\le H_{1000}-\ln1000<0.578$.

On the other hand $u\ge a\ge\sqrt{n!}/48$, since $a(a+1)\le4a^2$ for $a\ge1$. Integration of $\ln t$ gives $\ln n!\ge n\ln n-n+1$, so $\ln u/n>\tfrac12\ln n-0.501$, a contradiction. The bound on $p$ follows from $v_p(u)\le n/(p-1)$. Consecutive integers are coprime, so the two primes must be distinct. [Dusart, *Explicit estimates of some functions over primes*, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4)

Asymptotically the same argument gives a larger constant. For fixed $c>0$ and $E=\lfloor c\sqrt n\rfloor$, the prime sum is at most $nH_E+o(n)$ by the same Chebyshev estimate. Thus for every $0<c<e^{-1/2-\gamma}$ and sufficiently large $n$, both factors of a putative solution contain an exponent greater than $c\sqrt n$. Related restrictions on fixed power-free exponents for the original Brocard equation appear in [Naciri, *On the Brocard–Ramanujan equation with 7-free integers and prime powers*](https://math.colgate.edu/~integers/z71/z71.pdf).

In fact, for every fixed $0\le\alpha<1/2$, each factor $u\in\{a,a+1\}$ has $\gg_\alpha n^{1/2-\alpha}/\ln n$ distinct prime divisors occurring to exponents greater than $n^\alpha$. To see this, truncate the contribution to $\ln u$ from each prime at $E=\lfloor n^\alpha\rfloor$. The preceding bound on the truncated sum gives $nH_E+o(n)\le\alpha n\ln n+O_\alpha(n)$, since all arguments of $\vartheta$ are at least $n^{1-\alpha}$. For the primes $P_\alpha(u)=\{p:v_p(u)>E\}$, use $v_p(u)\le n/(p-1)$ to bound the excess. Comparing with $\ln u\ge\tfrac12\ln n!-\ln48$ gives
$$
\sum_{p\in P_\alpha(u)}\frac{\ln p}{p-1}
\ge (1/2-\alpha)\ln n-O_\alpha(1).
$$
The weights $\ln p/(p-1)$ decrease in $p$. If $R=\#P_\alpha(u)$, the left side is at most the sum over the first $R$ primes. Partial summation with Dusart's estimate gives $\sum_{p\le x}\ln p/(p-1)=\ln x+O(1)$. The $R$-th prime is $O(R\ln(R+1))$ by the prime number theorem. Thus $R\ln(R+1)\gg_\alpha n^{1/2-\alpha}$, and $R\le n$ gives the claimed bound. In particular each consecutive factor must contain $\gg n^{1/4}/\ln n$ distinct primes with exponents greater than $n^{1/4}$.

### Uniform Wilson congruence for prime offsets

Fix an integer $d\ge1$ and suppose $p=n+d$ is prime with $n\ge6$. Set $A=(d-1)!$. Wilson's theorem gives $A n!\equiv(-1)^d\pmod p$. Hence a square solution must satisfy
$$
(Ay)^2\equiv D_d\pmod p,\qquad
D_d=(12A)^2+(-1)^d A.
$$
The integer $D_d$ lies strictly between consecutive squares on the appropriate side of $(12A)^2$ because $24A-1>A$. Its squarefree part is therefore greater than one. Quadratic reciprocity gives a nonprincipal real character on the primes away from its discriminant. The prime number theorem in arithmetic progressions then gives, for each fixed $d$, $(1/2+o(1))X/\ln X$ indices $n\le X$ with $n+d$ prime for which the congruence rules out a square solution. For example, at $d=1$ the test uses $D_1=143$, and at $d=2$ it uses $D_2=145$.

Every fixed finite list of moduli eventually divides $n!$, and $y=12$ then satisfies the congruence modulo each of them. The Wilson test obtains information by using a modulus that grows with $n$. Helou and Haddad use the corresponding Wilson identity for the original shift $1$. [Helou–Haddad, *A note on a problem of Brocard–Ramanujan*, Lemma 1.1](https://pure.psu.edu/en/publications/a-note-on-a-problem-of-brocard-ramanujan/)

### A polylogarithmic bound on the number of solutions

**Proposition.** For every fixed positive integer $C$,
$$
\#\{n\le X:n!=C a(a+1)\text{ for some }a\ge1\}
=O_C((\ln(2X))^3).
$$
In particular, for every fixed positive integer $c$, the same bound holds for $n!+c^2=y^2$. For sufficiently large $n$ we have $4c^2\mid n!$. Then $c\mid y$, and $|y|/c$ is odd. Writing $|y|/c=2a+1$ gives $n!=4c^2 a(a+1)$. The cases $c=12$ and $c=1$ give the present tail and the original Brocard–Ramanujan equation.

**Proof.** Take $N$ sufficiently large in terms of $C$ that $C\mid N!$. Consider the solutions $n_i$ in $[N,N+H]$, where $H$ is an integer with $0\le H\le N/(16\ln(2N))$. Write $D=N!/C=\prod_p p^{e_p}$, $B=\ln D$, and $D_*=(N+H)!/C$. In every solution with consecutive factors $a_i,a_i+1$, the entire power $p^{e_p}$ divides exactly one factor. For each $p\mid D$ record $s_i(p)=+1$ if $p^{e_p}\mid a_i$, and $s_i(p)=-1$ otherwise.

For distinct solutions $i,j$, let $D_+$ be the product of the powers $p^{e_p}$ where the signs agree and $D_-$ the product where they differ. Then
$$
D_+D_-=D,\qquad D_+\mid(a_i-a_j),\qquad D_-\mid(a_i+a_j+1).
$$
The difference is nonzero because the factorials strictly increase in this interval. Also $a_i,a_j\le\sqrt{D_*}$. Thus $D_+,D_-\le3\sqrt{D_*}$, which gives
$$
\left|\sum_{p\mid D}e_p\ln p\,s_i(p)s_j(p)\right|
=|\ln D_+-\ln D_-|
\le \ln(D_*/D)+2\ln3
=:\Delta .
$$
We have $\ln(D_*/D)\le H\ln(2N)\le N/16$ and hence $\Delta\le N/8$ for large $N$. Also $e_2\ln2\ge(\lfloor N/2\rfloor-v_2(C))\ln2\ge N/4$ for sufficiently large $N$.

Multiply each entire sign vector by its own sign at $2$. The resulting vectors $t_i$ all have $t_i(2)=1$, and the pairwise absolute bounds remain unchanged. If there are $R\ge1$ solutions in the interval, then
$$
(e_2\ln2)R^2
\le \sum_{p\mid D} e_p\ln p\left(\sum_i t_i(p)\right)^2
\le RB+R(R-1)\Delta.
$$
It follows that $R\le B/(e_2\ln2-\Delta)\le 8\ln N$. Covering each dyadic interval $[Y,2Y)$ by $O(\ln Y)$ intervals of integer length at most $Y/(16\ln(4Y))$ yields $O((\ln Y)^2)$ solutions per dyadic interval. Summing over dyadic intervals up to $X$ proves the claim. $\square$

For comparison, Bui, Pratt and Zaharescu's Theorem 1.1 gives $O(X^{33/34})$ for the more general polynomial-factorial equation and applies with $P(y)=y^2-c^2$. The argument here uses the factorization into two linear terms of fixed difference. [Bui–Pratt–Zaharescu, *Power savings for counting solutions to polynomial-factorial equations*](https://arxiv.org/abs/2204.08423)

The $abc$ conjecture implies finiteness directly from the consecutive-product equation. Applying it to $(1,a,a+1)$ gives $a+1\ll_\varepsilon\operatorname{rad}(a(a+1))^{1+\varepsilon}$. The radical is at most $\exp(\vartheta(n))=\exp(O(n))$ because $a(a+1)\mid n!$. But $\ln(a+1)\ge\tfrac12\ln n!-\ln24$, contradicting the conditional upper bound for sufficiently large $n$.

### Prime-power assignments and gaps between two solutions

Fix a positive integer $C$. Suppose $n<m$ are two solutions of $n!=C a(a+1)$ and $m!=C b(b+1)$, with $a,b\ge1$. Put $D=n!/C$ and $K=m!/n!$. A prime $p\mid D$ is assigned to the factor divisible by the full $p$-power of $D$ in each consecutive pair. Write $D_+$ for the product of the prime powers whose assignments agree and $D_-$ for the product of those whose assignments differ. The primes in each product are disjoint and $D_+D_-=D$. Then
$$
b-a=D_+u,\qquad b+a+1=D_-v,\qquad uv=K-1
$$
for positive integers $u,v$. The last identity follows by subtracting $a(a+1)$ from $b(b+1)$. Since $b\le\sqrt{DK}$, both $D_+$ and $D_-$ are at most $3\sqrt{DK}$. Each is therefore at least $\sqrt{D/K}/3$.

**Separation from a shared assignment.** Fix $0<\eta<1/2$. If the two assignments agree for every prime $p\le n^{1/2+\eta}$ dividing $D$, or differ at every such prime, then
$$
m\ge(1+2\eta-o(1))n\qquad(n\to\infty).
$$
Indeed, Legendre's formula and partial summation of Dusart's Chebyshev estimate used above give, for fixed $0<t<1$,
$$
\sum_{p\le n^t}v_p(D)\ln p=t n\ln n+O_{t,C}(n).
$$
We use $\sum_{p\le x}\ln p/p=\ln x+O(1)$. Replacing $v_p(n!)$ by $n/p$ contributes $O(n+\pi(n^t)\ln n)=O_t(n)$, since the terms beyond the first in Legendre's formula sum to at most $n/(p(p-1))$ for each prime. The fixed factor $C$ contributes only $O_C(1)$. With $t=1/2+\eta$, the full weight on the left belongs to a single product $D_+$ or $D_-$. Its logarithm is at most $\tfrac12\ln(DK)+\ln3=\tfrac12\ln(m!/C)+\ln3$. Stirling's formula gives the stated inequality, with error $O_{\eta,C}(n/\ln n)$ in the lower bound for $m$ if $m<2n$. The inequality holds directly for $m\ge2n$.

More quantitatively, fix $0<\delta<1/2$ and suppose $m\le(2-2\delta)n$. For any $0<\lambda<\delta$, **each** of $D_+$ and $D_-$ contains $\gg_{\delta,\lambda,C} n^{\delta-\lambda}/\ln n$ distinct primes at most $n^{1-\lambda}$. Their logarithms are each at least $\delta n\ln n-O_C(n)$ by the lower bound $\sqrt{D/K}/3$ and Stirling's formula. The total weight from primes above $n^{1-\lambda}$ is at most $\lambda n\ln n+O_{\lambda,C}(n)$ by the same prime sum. If one product contains $L$ primes below the cutoff, the weights $\ln p/(p-1)$ decrease with $p$, so the first $L$ primes maximize the sum of these weights. Their largest prime is $O(L\ln(L+1))$. Since $v_p(D)\le n/(p-1)$ and $\sum_{p\le x}\ln p/(p-1)=\ln x+O(1)$, we obtain $\ln(L\ln(L+1))\ge(\delta-\lambda)\ln n-O_{\delta,\lambda,C}(1)$, as required.

There is also an exact arithmetic constraint on the normalized square roots. If $g=\gcd(2a+1,2b+1)$, then
$$
g^2\mid K-1,\qquad \gcd(g,m!)=1 .
$$
The first assertion follows from $(2b+1)^2-K(2a+1)^2=1-K$. For $m$ sufficiently large in terms of $C$, every prime $p\le m$ divides $m!/C$, which gives the second assertion from $(2b+1)^2=1+4m!/C$. Also $\gcd(b-a,b+a+1)=g$ because these two expressions sum to $2b+1$ and differ by $2a+1$, both odd. As $g$ is coprime to $D$, this gives $\gcd(u,v)=g$. In particular, for a gap of one or two and large $n$, $u$ and $v$ are coprime since $K-1<(m+1)^2$. If $K$ is a square, say $K=t^2$, the same identity implies $t(2a+1)+(2b+1)\le K-1$ by factoring the left side. Both terms in that sum are strictly greater than $2\sqrt{DK}$, which forces $K>16D$. In particular, for $C=576$ the adjacent pair $(m-1,m)$ with $m$ a square cannot consist of two solutions for $m-1\ge9$, since $16(m-1)!/576\ge m$ throughout that range.

These conditions constrain pairs of hypothetical large solutions, including pairs too far apart for the short-interval count. They leave open the existence of isolated large solutions.

### Weighted residues of factorial valuations

For every fixed integer $q\ge2$ and residue $a\bmod q$,
$$
\sum_{\substack{p\le n\\v_p(n!)\equiv a\bmod q}} v_p(n!)\ln p
=\left(\frac1q+o(1)\right)n\ln n.
$$
This averages over the prime $p$ for each $n$. It does not require an average over $n$.

**Reciprocal phases over primes.** Write $e(x)=e^{2\pi i x}$. Fix a nonzero vector $(c_1,\ldots,c_J)$ of real numbers, let $s$ be its first nonzero index, and put $f(t)=n\sum_{i=1}^J c_i t^{-i}$. For fixed $0<\delta<A$, on every dyadic scale $P$ with $P^\delta\le F:=nP^{-s}\le P^A$ we have
$$
\sum_{p\in I}(\ln p)e(f(p))\ll P^{1-\eta}
$$
for every subinterval $I\subset[P,2P]$, with $\eta>0$ depending only on the fixed parameters. Here and below implicit constants may depend on the fixed coefficient vector.

We use the classical derivative test in the following form. If $g$ has a derivative of order $r\ge3$ of constant sign and absolute size $\asymp G/L^r$ on a dyadic interval of scale $L$, then on any subinterval its exponential sum is
$$
\ll L\left(L^{-2/2^r}+(G/L^r)^{1/(2^r-2)}+G^{-2/2^r}\right).
$$
For a shorter subinterval this follows by increasing its length to $L$ in the three bounds after multiplication by length. The three powers of the length are nonnegative. Intervals of bounded length can be treated trivially. Changing the sign of the phase accommodates a negative derivative. In particular, for $L\gg P^{1/4}$ and $P^\varepsilon\ll G\ll P^A$ with a fixed $\varepsilon>0$, an order $r>4(A+2)$ gives $O(LP^{-\eta_0})$ for some $\eta_0>0$. [Arias de Reyna, *Explicit van der Corput's $d$-th derivative estimate*, Theorem 11](https://arxiv.org/pdf/2407.02094#page=10)

To apply this, use Vaughan's identity with $U=V=P^{1/4}$ (rounded down). In convolution notation it is
$$
\Lambda=\mu_{\le U}*\log+\Lambda_{\le V}
-\mu_{\le U}*\Lambda_{\le V}*\mathbf1
+\mu_{>U}*\Lambda_{>V}*\mathbf1,
$$
where $\mathbf1$ is the constant-one arithmetic function. The term $\Lambda_{\le V}$ vanishes on $I$. In the first and third terms of the displayed identity, fix the outside variable $a\le UV$ and sum in $b$ with $ab\in I$. The inner scale is $L\asymp P/a$ and the derivative of order $r$ of $f(ab)$ has constant sign and absolute size $\asymp F/L^r$. Indeed its term from $c_s$ dominates the terms of higher inverse degree by a relative $O(P^{-1})$. The derivative estimate, with partial summation for the factor $\log b$, gives a power saving after summing in $a$. The outside coefficients have absolute values at most $1$ in the first term and $\ln a$ in the third, using $\sum_{d\mid a}\Lambda(d)=\ln a$.

In the last term, group $\Lambda_{>V}*\mathbf1$ as one coefficient and subdivide into dyadic ranges $a\asymp M$, $b\asymp L$ with $ML\asymp P$ and $M,L\gg P^{1/4}$. Both coefficients have absolute values $O(\ln(2P))$. Apply Cauchy–Schwarz in $b$ and expand the square in $a$. With $\xi=\min(\delta/2,1/8)$, pairs with $|a-a'|\le MP^{-\xi}$ contribute trivially and number $O(M^2P^{-\xi}+M)$. For each other pair the phase $f(ab)-f(a'b)$ on the common interval in $b$ has derivative of order $r$ of constant sign and size
$$
\asymp \frac{G}{L^r},\qquad G=F\frac{|a-a'|}{M}.
$$
For each inverse degree $i$, the mean-value theorem gives $|a^{-i}-(a')^{-i}|\asymp_i |a-a'|M^{-i-1}$, so the term from $c_s$ still dominates uniformly even when the two variables are close. Here $P^{\delta-\xi}\ll G\ll P^A$. The derivative bound saves a fixed power of $P$ in the inner sum. Thus the Cauchy–Schwarz bound, squared, is $\ll (ML)^2P^{-\eta_1}$ for some $\eta_1>0$ after absorbing logarithms. Summing the dyadic pieces proves the claim with $\Lambda$ weights. Removing proper prime powers costs $O(P^{1/2}(\ln P)^2)$. [Vaughan's identity](https://encyclopediaofmath.org/wiki/Vaughan_identity)

**Distribution of the valuations.** Fix $\alpha>0$ small. Restrict to dyadic prime blocks above $n^\alpha$ and below $n^{1-\alpha}$, deleting blocks that meet a fixed small power-neighborhood of any threshold $p=n^{1/i}$ with $i\le\lceil1/\alpha\rceil$. In each surviving block there is a fixed $J$ for which $v_p(n!)=\sum_{i=1}^J\lfloor n/p^i\rfloor$. The vector with coordinates $\{n/(qp^i)\}$ for $1\le i\le J$ is uniformly distributed modulo one on that block with weight $\ln p$. For any nonzero fixed integer Fourier frequency vector, the preceding exponential estimate applies with $c_i$ the corresponding frequency divided by $q$. The first nonzero term has $F\ge P^\delta$ for some fixed $\delta>0$ because the block is separated from $n^{1/J}$ by a fixed power, and $F\le P^A$ for some fixed $A$ because $P\ge n^\alpha$. The bounds also hold at all subinterval endpoints. By approximation of boxes by trigonometric polynomials and the prime number theorem, every box with sides from the partition into $q$ equal intervals has relative mass $q^{-J}+o(1)$, with absolute error $o(P)$ in the weighted sum, uniformly on these blocks and subintervals. The floor identities
$$
\lfloor n/p^i\rfloor \equiv \left\lfloor q\{n/(qp^i)\}\right\rfloor \pmod q
$$
then give mass $1/q$ for each sum of floor residues. By partial summation, each surviving block has discrepancy $o(1)$ with weight $\ln p/p$, uniformly with the deleted neighborhoods fixed.

The discarded primes have weight at most $(2\alpha+O_\alpha(\varepsilon))\ln n+O_\alpha(1)$ if each power-neighborhood has radius $\varepsilon$ on the logarithmic scale, by Mertens' theorem. The block endpoints affect this bound by $O_\alpha(1)$. Let $n$ tend to infinity, then shrink $\varepsilon$ and finally $\alpha$. This proves that the primes in each valuation residue class have weight $(1/q+o(1))\ln n$. Finally $|v_p(n!)-n/p|\le1+n/(p(p-1))$ by Legendre's formula, and the error summed with weight $\ln p$ is $O(n)$. The stated weighted formula follows. For $n!/C$ with fixed positive integer $C$, the same asymptotic holds: only the finitely many primes dividing $C$ change class or valuation, and their full weight is $O_C(n)$.

### Pell indices for large square solutions

Fix a positive integer $C$ and suppose $x^2=1+n!/C$ with $x>0$. Write $n!/C=dz^2$ with $d$ squarefree, and let $\epsilon=u+v\sqrt d$ be the fundamental positive integer solution of $u^2-dv^2=1$. For all sufficiently large $n$, we have
$$
x+z\sqrt d=\epsilon^j,\qquad j\in\{1,2\}.
$$
In particular the only possible nonfundamental solution has $x=2u^2-1$.

To see this, every prime in $(n/2,n]$ occurs to exponent one in $n!/C$ for large $n$, so $d>1$ and $\ln d\gg n$. The Pell parametrization and $\epsilon>\sqrt d$ give $j=O(\ln n)$, since $\ln(x+z\sqrt d)=\frac12\ln(n!/C)+O(1)$. If $p\mid d$ and $p>j$, expanding $\epsilon^j$ shows that
$$
z/v\equiv ju^{j-1}\not\equiv0\pmod p.
$$
Here $p\nmid u$ by the Pell equation. Thus $v_p(v)=v_p(z)$ for these primes. The preceding weighted residue result with $q=2$ gives $\sum_{p\mid d}v_p(n!/C)\ln p=(1/2+o(1))n\ln n$. Removing primes $p\le j=O(\ln n)$ costs $O(n\ln\ln n)$ by Mertens' theorem and Legendre's formula. Subtracting $\sum_{p\mid d}\ln p=O(n)$ to pass from the exponents of $n!/C$ to the exponents of $z$ now gives
$$
\ln v\ge\left(\frac14-o(1)\right)n\ln n.
$$
Therefore $j\ln\epsilon=\ln(x+z\sqrt d)$ and $\ln\epsilon\ge\ln v$ imply $j\le2+o(1)$. This proves the claim uniformly over the solutions for the fixed $C$.

There is a further necessary condition in the remaining index-two case. Then $z=2uv$ and $u>v\sqrt d$, so $n!/C=4du^2v^2>4d^2v^4$. For every odd $p\mid d$ we have $v_p(v)=v_p(z)$, and at $p=2\mid d$ we have $v_2(v)=v_2(z)-1$. Hence
$$
\sum_{p\mid d}v_p(n!/C)\ln p\le 2\ln v+\ln d+2\ln2
<\frac12\ln(n!/C)+\ln2 .
$$
This compares the full logarithmic weight at odd-exponent primes to half the total factorial weight.

For $144+n!=y^2$ take $x=y/12$ and $C=144$, since $12\mid y$ for large $n$. For $8+n!=2y^2$ take $x=y/2$ and $C=8$. The original Brocard equation uses $C=1$. The field and its fundamental solution still depend on $n$.

**Extension to several suffix terms.** Fix a positive integer $c$ and constants $1/2<\rho\le1$ and $\lambda\ge1$. Let $W$ be a sum of distinct factorials with least index $m$, greatest index $N\le\lambda m$, and second index at least $m+m^\rho$ if there is a second term. Suppose $c+W$ has the same squarefree part as $c$. Then for large $m$ we may write $(c+W)/c=x^2$ and $W/c=dz^2$ with integers $x,z>0$ and $d$ squarefree. The same Pell index satisfies
$$
j\le\frac{2\lambda}{\rho}+o(1).
$$
In particular $j\in\{1,2\}$ for large $m$ if $\lambda<3\rho/2$.

Indeed $Q=W/m!$ is congruent to $1$ modulo every prime $p\le m^\rho$, since each term after the first contributes a product of at least $m^\rho$ consecutive integers. Hence $v_p(W/c)=v_p(m!/c)$ for these primes. The weighted residue proof above also applies to any fixed power range $m^\alpha<p\le m^\beta$ with $0<\alpha<\beta\le1$, yielding weight $(\beta-\alpha)m\ln m/2+o(m\ln m)$ on the odd class there. For any fixed $1/2<\theta<\rho$ this implies $\ln d\gg m^\theta\ln m$, using the primes between $m^\theta$ and $m^\rho$. Since $\ln(x+z\sqrt d)\le\frac12\ln N!+O_c(1)$, initially $j=O(m^{1-\theta})$. Choose $\beta$ strictly between $1-\theta$ and $\rho$. The odd-exponent primes in $(m^\beta,m^\rho]$ exceed $j$, so their contribution to $\ln v$ is at least $(\rho-\beta)m\ln m/4+o(m\ln m)$. This first proves $j=O(1)$. We can then use the full range of primes up to $m^\rho$ in the bound for $v$, discarding only bounded primes at cost $O(m)$, to obtain $\ln v\ge(\rho/4-o(1))m\ln m$. Comparing with the upper bound on $\ln(x+z\sqrt d)$ gives the displayed inequality.

### Small squarefree parts of Pell norms and adjacent factors

There is an absolute $\kappa>0$ with the following property. For large $n$, let $d$ be any positive squarefree integer with
$$
\sum_{\substack{n/2<p\le n\\p\nmid d}}\ln p<n/16 .
$$
For every nonzero signed squarefree integer $A$ with $|A|\le n^\kappa$ and $A\ne1$, the equation
$$
U^2-dV^2=A t^2,\qquad t\ge1,
$$
has no integer solution with $t\ge1$. Equivalently, $A$ is excluded even as a rational norm from $\mathbb Q(\sqrt d)$. This applies to the squarefree part $d$ of $n!/C$, and excludes the negative Pell equation for this $d$.

To prove this, write $\chi$ for the nontrivial real character of the discriminant of $\mathbb Q(\sqrt A)$, with modulus $q\le4|A|$. There is an absolute $\kappa_0>0$ such that for all sufficiently large $n$ and $q\le n^{\kappa_0}$,
$$
\sum_{\substack{n/2<p\le n\\\chi(p)=-1}}\ln p\ \ge\ n/16.
$$
Apply Thorner and Zaman's Theorem 1.1 with $x=n$ and $h=n/2$. When an exceptional character $\chi_1$ exists modulo $q$, use only reduced classes $r$ with $\chi(r)=\chi_1(r)=-1$. If $\chi_1 = \chi$, these are all $\varphi(q)/2$ classes with $\chi(r)=-1$; if $\chi_1 \ne \chi$, the two distinct nontrivial quadratic characters have a surjective joint map to $\{1,-1\}^2$, yielding $\varphi(q)/4$ such classes. Thus in all cases (including when no exceptional character exists, which gives $\varphi(q)/2$ classes) there are at least $\varphi(q)/4$ selected classes, and in every selected class the theorem's main-term multiplier $\lambda$ is at least one. Fix its error parameter at $1/100$ and take $\kappa_0$ small enough that $h/\varphi(q)\ge n^{32/37+1/100}$ and that the relative error has absolute value at most $1/4$ for large $n$. The latter is possible because at $h=n/2$ the denominator in the theorem's error exponent is $\ln q+o(\ln n)$. Thus each selected class contributes at least $3h/(4\varphi(q))$, giving $\psi$-weight at least $\frac{3}{32}n$ upon summation; subtracting proper prime powers $O(\sqrt{n})$ yields $\sum_{n/2<p\le n,\, \chi(p)=-1}\ln p \ge n/16$ for large $n$ with strict margin. Choose $\kappa$ with $0<\kappa<\kappa_0$ to absorb the factor four in $q\le4|A|$. [Thorner–Zaman, *Refinements to the prime number theorem for arithmetic progressions*, Theorem 1.1](https://arxiv.org/abs/2108.10878)

The bound on missing primes ensures that one prime counted above divides $d$. For that prime $\left(\frac{A}{p}\right)=-1$. Reduction of the norm equation modulo $p$ forces $p\mid t$ and $p\mid U$. As $p^2\mid U^2-At^2=dV^2$ and $d$ is squarefree, $p\mid V$ as well. Dividing $U,V,t$ by $p$ gives the same equation with a smaller positive $t$, contrary to the existence of a solution with minimal $t$.

For the square solutions $x^2=1+n!/C$, write the consecutive factors for large $n$ as
$$
\frac{x-1}{2}=a u^2,\qquad
\frac{x+1}{2}=b v^2,\qquad
ab=d,
$$
where $a,b$ are positive and squarefree. These factorizations follow from $x$ odd, $z$ even, and $(x-1)(x+1)=d z^2$, since the two half-factors are coprime. They satisfy $b v^2-a u^2=1$. Multiplying by $-a$ or $b$ gives the two integer norms $(a u)^2-d v^2=-a$ and $(b v)^2-d u^2=b$. Hence
$$
a>n^\kappa,\qquad b=1\quad\text{or}\quad b>n^\kappa.
$$
Moreover $b=1$ holds exactly when the Pell index $j$ is even. If $b=1$, then $v^2-d u^2=1$ and $x+z\sqrt d=(v+u\sqrt d)^2$. Conversely, writing an even-index solution as the square of $s+t\sqrt d$ with $s^2-dt^2=1$ gives $(x+1)/2=s^2$. Thus for a large single-factorial solution both squarefree parts exceed $n^\kappa$ in the fundamental case, while $b=1$ in the index-two case.

The same restrictions on the two adjacent factors apply to fixed prefixes with short suffixes. Fix a positive integer $c$ and write $c=d_0s^2$ with $d_0$ squarefree. For a nonempty finite set $T$ of positive indices, let $m=\min T$, $N=\max T$, and $W=\sum_{n\in T}n!=m!Q$. Suppose $c+W=d_0 y^2$ has the same squarefree part as $c$. For large $m$, $4c\mid W$ implies $x=y/s$ can be taken positive and odd with $x^2=1+W/c$. Write $W/c=d z^2$. A prime in $(m/2,m]$ can be missing from $d$ only if it divides $Q$, since it occurs exactly once in $m!$ and does not divide $c$ for large $m$. The logarithmic weight of missing primes is at most $\ln Q\le \ln(2)+\ln(N!/m!)$. For any fixed $0\le\alpha<1/16$, the width condition $N-m\le\alpha m/\ln m$ makes this less than $m/16$ when $m$ is large. The norm obstruction therefore applies with $n=m$, and the adjacent half-factors of $x$ have squarefree parts $a>m^\kappa$ and either $b=1$ or $b>m^\kappa$. Again $b=1$ is equivalent to even Pell index for the corresponding $d$. The argument covers square sums with square prefix $c$ and arbitrary suffix cardinality in this width range.

**Counting the small signed squarefree classes over a block.** Fix $B_0>0$ and an integer $k>3B_0$. Among all solutions of $x^2=1+n!/C$ with $X\le n\le2X$ for fixed $C$, at most $O_{C,B_0,k}((\ln X)^k)$ distinct values of $-a$ and $b$ have absolute value at most $(2X)^{B_0}$. Here $a,b$ are the squarefree parts of the adjacent half-factors above. More generally the same bound counts signed squarefree integers of this size that occur as rational norms in any of the fields $\mathbb Q(\sqrt{\operatorname{sf}(n!/C)})$ in the block.

For $X\le n\le3X/2$, every prime in $(3X/4,X]$ divides $\operatorname{sf}(n!/C)$ for large $X$. Use $(X,3X/2]$ for the other half of the block. If a signed squarefree integer $A$ is such a norm, at every prime $p$ of the chosen interval the symbol $(A/p)$ is either $1$ or $0$, by the same descent. There are at most $O_{B_0}(1)$ zero symbols because each such prime divides $A$ and exceeds $3X/4$. Let $J$ count the classes in this half block and let $\chi_A$ denote the quadratic character for $A$, including the trivial case $A=1$. For each row the character sum over all products $P$ of $k$ distinct primes of the chosen interval is $\gg_{B_0,k}(X/\ln X)^k$ by the prime number theorem and the bound on zero symbols. There are no negative summands. If $\mathcal R$ denotes this set of products, Cauchy–Schwarz bounds the combined sum by
$$
J^2|\mathcal R|\ll_{B_0,k}\sum_{n\le(2X)^k}\left|\sum_A\chi_A(n)\right|^2.
$$
The product of distinct rows has mean zero over a common period of length at most $16(2X)^{2B_0}$, since their fundamental discriminants are distinct. Each diagonal sum is at most $(2X)^k$. Thus the right side is $O(JX^k+J^2X^{2B_0})=O_{B_0,k}(JX^k)$, using $J=O_{B_0}(X^{B_0})$ and $k>3B_0$. Since $|\mathcal R|\gg_k(X/\ln X)^k$, this gives the stated bound.

### Linear constraints on full prime-power assignments

Let $L=n!/C$ be a positive integer, and consider $L=A(A+1)$ with $A\ge1$. In this subsection the divisor is that of the consecutive-product equation, so $C=576$ for the $144$-shifted square. Factor $L=\prod_i q_i$ with $q_i=p_i^{e_i}$ the full power of its prime. Since adjacent factors are coprime, each $q_i$ belongs to one factor. Set $y_i=1$ if $q_i\mid A+1$, and $y_i=0$ otherwise. Then
$$
\prod_{j\ne i}q_j^{y_j}\equiv
\left(-\prod_{j\ne i}q_j\right)^{y_i}\pmod{q_i}.
$$
For $y_i=0$, this says $A+1\equiv1\pmod{q_i}$. For $y_i=1$, it says $A\equiv-1\pmod{q_i}$ by cancelling the units belonging to $A+1$ in the displayed congruence. If these congruences hold for every $i$, the two factors formed from the assignment have difference $1$ modulo $L$. When both factors exceed one, their difference has absolute value less than $L-1$, so the congruences force the difference to be exactly one.

Take a quadratic character $\chi_i$ modulo $q_i$ and write $\ell_i(u)\in\mathbb F_2$ for the bit defined by $\chi_i(u)=(-1)^{\ell_i(u)}$ on units. Use the Legendre symbol at odd $p_i$. At $p_i=2$, use the nontrivial character modulo $4$ when $e_i\ge2$ and the character $(2/\cdot)$ modulo $8$ when $e_i\ge3$. The equation implies the homogeneous row
$$
\sum_{j\ne i}\ell_i(q_j)y_j+
\ell_i\left(-\prod_{j\ne i}q_j\right)y_i=0.
$$
These are binary character equations of the same form as the equations used for quadratic discriminant splittings. Here the rows also include primes whose exponents in $L$ are even. [Fouvry–Klüners, *On the negative Pell equation*, Definition 2](https://www.imo.universite-paris-saclay.fr/~etienne.fouvry/prepublications/OnthenegativePellequationpdf.pdf#page=17)

An even-exponent column can occur only in its own prime's rows, since every quadratic character takes value one on a unit square. It is thus either free, determined by a single row, or determined with additional constraints on the odd-exponent columns if a second row occurs at $2$. Eliminating these variables gives a binary system for the squarefree part of $A+1$. For actual solutions of the normalized square equation $x^2=1+4L$ with $d>1$, the zero vector of this projected system corresponds to even Pell index by the preceding factorization. For each surviving vector, multiply the prime powers forced into $A+1$ to obtain a lower bound $B_{\min}$ and multiply also the free prime powers to obtain an upper bound $B_{\max}$. An actual solution must then satisfy $B_{\min}(B_{\min}-1)\le L\le B_{\max}(B_{\max}-1)$. The [partition sieve](../experiments/pell_partition_sieve.py) implements these exact character and size tests. With $C=576$ and $9\le n\le2000$, the projected dimension is at most one. The two tests together exclude odd Pell index at 1,986 of the 1,992 indices, and exclude both parities at 1,976 indices. The remaining indices pass necessary conditions only.

**Rank from quadratic reciprocity.** For arbitrary $L$, let $s$ be the number of primes $p\equiv3\pmod4$ that occur to odd exponent in $L$. The projected system has rank at least $\lfloor s/2\rfloor$. In particular, for fixed $C$ and $L=n!/C$, it has rank at least
$$
\left(\frac{\ln2}{4}-o(1)\right)\frac{n}{\ln n}.
$$
Its squarefree assignments therefore number at most
$$
\exp\left(\left(\frac{3(\ln2)^2}{4}+o(1)\right)\frac{n}{\ln n}\right).
$$

To see this, restrict both the rows and the columns to the $s$ primes. These rows contain no even-exponent variable, so the resulting square matrix $M$ is a submatrix of the projected constraints. For distinct selected primes $p,q$, the exponent on $q$ is odd, so $M_{p,q}$ is the bit of $(q/p)$. Quadratic reciprocity for two primes $3\pmod4$ gives $M_{p,q}+M_{q,p}=1$ in $\mathbb F_2$. The diagonal of $M+M^{\mathsf T}$ is zero, irrespective of the diagonal of $M$. Writing $J_s$ for the all-ones matrix, we have $M+M^{\mathsf T}=I_s+J_s$. Its kernel consists of the vectors satisfying $v=(\sum_i v_i)\boldsymbol 1$, so its rank is $s$ for even $s$ and $s-1$ for odd $s$. Since its rank is at most twice $\operatorname{rank}M$, the desired lower bound follows. The same reciprocity block occurs in classical work on Rédéi matrices. [Quadratic reciprocity](https://math.mit.edu/classes/18.782/2013fa/LectureNotes3.pdf) · [Watkins, *Distribution of the 2-Selmer rank under twisting*, p. 120](https://www.numdam.org/item/10.5802/pmb.46.pdf#page=63)

For the factorial asymptotic, write $d$ for the squarefree part of $L$. Fix an integer $K\ge1$. For all sufficiently large $n$, each prime in $(n/(k+1),n/k]$ has exponent $k$ in $L$ for $1\le k\le K$, because these primes exceed $\sqrt n$ and do not divide $C$. For each fixed $k$, the prime number theorem gives $(1/(k(k+1))+o(1))n/\ln n$ primes in that interval, and the fixed-progression prime number theorem gives half as many in the class $3\pmod4$. The omitted primes below or at $n/(K+1)$ are at most $(1/(K+1)+o(1))n/\ln n$. Letting $n$ tend to infinity and then $K$ tend to infinity gives
$$
\omega(d)=(\ln2+o(1))\frac{n}{\ln n},
\qquad
s=\left(\tfrac12\ln2+o(1)\right)\frac{n}{\ln n},
$$
since $\sum_{k\ \mathrm{odd}}1/(k(k+1))=\ln2$. There are $\omega(d)$ variables in the projected system. Subtracting the rank and taking the corresponding power of two proves the assignment bound. [Prime number theorem in fixed progressions](https://kskedlaya.org/ant/chapter-5.html)

For a fixed prefix $c$ and short suffix whose addition leaves its squarefree part unchanged, retain the notation $W=m!Q$ from the preceding subsection and set $L=W/(4c)$. If $N-m\le\alpha m/\ln m$ for a fixed $0\le\alpha<\tfrac12\ln2$, the projected rank is at least
$$
\left(\frac{\ln2}{4}-\frac{\alpha}{2}-o(1)\right)\frac{m}{\ln m}.
$$
Indeed, in the finitely many odd-exponent bands with $p>m/(K+1)$, primes can be lost only if they divide $Q$. All these primes have logarithm $\ln m+O_K(1)$ and their total logarithmic weight is at most $\ln Q\le(\alpha+o(1))m$. After discarding at most $(\alpha+o(1))m/\ln m$ such primes, let $K\to\infty$ in the asymptotic count for the residue class $3\pmod4$ and apply the same matrix argument. This bound allows arbitrary suffix cardinality.

### Exact verification through $2\times10^8$

The deterministic sieve found only $n=7$ in $6\le n\le2\times10^8$, with $144+7!=72^2$. A recorded witness prime makes $144+n!$ a quadratic nonresidue at every other index. The same run found zero cubes of the form $8+n!$ in $4\le n\le2\times10^8$. The independent Jacobi-symbol implementation confirmed the square result through $10^8$. For the larger run, a separate check using Wilson's theorem to initialize the factorial residues verified both equations on the final 4,096 indices, using Jacobi symbols for squares. [Run summary](../experiments/shifted_tails_2e8_summary.json)

```sh
python -O -X utf8 experiments/run_shifted_tails_sieve.py --max-n 100000000 --json-out repro-shifted-tails-1e8.json
```
