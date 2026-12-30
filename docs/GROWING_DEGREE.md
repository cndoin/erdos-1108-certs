# A bound for the full exponent from the first three indices

**Paper argument for review.** Consider a sum of distinct factorials with first three indices $1<a<b$ (the first is 1) and maximum $N$. Suppose it is $y^k$, with $y,k\ge2$. There is no restriction on indices after $b$. As $k\to\infty$ along any sequence of such solutions,
$$
 k^{1-o(1)} \le \frac{N\log N}{b\log a}. \tag{1}
$$
Equivalently, for every $\varepsilon>0$, the right side is at least $k^{1-\varepsilon}$ once $k$ is sufficiently large. The estimate treats composite $k$ directly.

For **four terms** $1+a!+b!+N!$, the [spectral estimate](../spectral/RootCut.lean) then gives
$$
 k\le \left(\frac{\log N}{\log\log N}\right)^{1+o(1)}.
$$
If $k$ is prime and tends to infinity, a more precise bound is
$$
 k\le \left(\frac{500}{49}+o(1)\right)\frac{\log N}{\log\log N}.
$$
In particular, bounded $N/b$ and bounded $\log b/\log a$ together force **bounded exponents** for any number of terms. This is not finiteness for any of the remaining small exponents. For only two moving indices see the stronger [fixed shift result](TWO_TAIL_EXPONENTS.md).

## 1. Separating two ranges of exponents

Put $z=a!$, $c=1+z$, $V=y^k-c$. Then $b!\mid V$ and $y^k\le2N!$. First,
$$
 k\ll \frac{N\log N}{b}(\log(2k))^2\log c. \tag{2}
$$
Indeed $y,c$ are odd integers greater than 1, and
$$
 b\ll v_2(b!)\le v_2(y^k-c)\ll (\log(2k))^2\log y\log c.
$$
For multiplicatively independent units the last inequality is [Bugeaud and Laurent, Théorème 3](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4) with $p=2$, $D=g=1$, exponents $(k,1)$ and heights $(y,c)$. For dependent units write $y=w^i,c=w^j$ with $w>1$ an odd integer and $ki>j$. By lifting the exponent,
$v_2(w^{ki-j}-1)\le v_2(w-1)+v_2(w+1)+v_2(ki-j)$, which suffices since $i\le\log y/\log2$. This step needs no primality of $k$.

To prove (1) by contradiction, pass to a subsequence on which $\log k/\log a$ is bounded or tends to infinity. In the latter case (2) proves (1), since $\log a\,\log c\,(\log(2k))^2=k^{o(1)}$. It remains to treat
$$
 k\to\infty,\qquad k\le a^C
$$
for some fixed $C$. We will show in this range that for a divisor $d=k^{o(1)}$ of $k$,
$$
 d\log y\ \ge\ (1/2-o(1))\, b\log a. \tag{3}
$$
This implies (1) by $k\log y\le\log(2N!)$. For primes $k$ we can take $d=1$.

## 2. Choosing a small divisor without losing much of the factorial

Put $x=(\log k)/\sqrt{\log\log k}$ and let $d$ be the gcd of $k$ with $\operatorname{lcm}(1,\ldots,\lfloor x\rfloor)$. Then $\log d\le\psi(x)=O(x)=o(\log k)$. For each prime $\ell\mid k$ with $v_\ell(d)<v_\ell(k)$ put $m_\ell=\ell^{v_\ell(d)+1}$. Thus $m_\ell>x$ and $\prod m_\ell\mid k$, so
$$
 \sum_\ell\frac1{\varphi(m_\ell)}\le\frac{2\log k}{x\log x}=o(1).
$$
Retain the primes $p\le a$ with $p\nmid k$ and $p\not\equiv1\bmod m_\ell$ for every such $\ell$. These are precisely the primes away from $k$ for which $\gcd(k,p-1)\mid d$. Write $M$ for the product of their full prime powers in $a!$. We claim
$$
 \log M=(1-o(1))\log z. \tag{4}
$$

Here are details of uniformity. The primes dividing $k$ have total weight $\sum\log p/p=o(\log a)$ by splitting at $\log a$. Below this point use $O(\log\log a)$ from partial summation, and above it use $\log k/\log a=O_C(1)$. Primes below $U=\exp(\sqrt{\log a})$ may also be discarded once at cost $O(\sqrt{\log a})$.

For $m_\ell\le(\log a)^3$ and $U\le t\le a$, use [Siegel–Walfisz](https://kskedlaya.org/ant/chapter-11.html) at the class 1 with error $O(t/\log^{10}t)$, subtracting the prime powers. Partial summation bounds the weight $\sum\log p/p$ in this interval by $\log a/\varphi(m_\ell)+O((\log U)^{-9})$. There are $O_C(\log a)$ moduli, so the total is $o(\log a)$. For larger $m_\ell$ bound the weight by summing over all $1+j m_\ell$, $j\ge1$, at cost $O(\log^2 a/m_\ell)$ per modulus. Their total is $O_C(1)$. Legendre's formula $v_p(a!)\le a/(p-1)$ now proves (4).

Put $q=k/d$ and $W=y^d$. Eventually $q\ge2$. Every retained prime satisfies $W\equiv1\bmod p$ by its order modulo $p$, and $W^q=1+z+V$. In fact $M\mid W-1$ since $p\nmid q$ and $a!\mid W^q-1$.

## 3. Integer interpolation forms of controlled size

A uniform coefficient bound is important when $b/a$ tends to infinity. For $l\ge0$ use the [two sets of nodes](THIRD_INDEX.md#2-two-explicit-interpolation-forms) $i$ and $i+1/q$, $0\le i\le l$. In the sum of $(1+X)^\lambda/\prod_{\mu\ne\lambda}(\lambda-\mu)$ over all nodes, replace the earlier scale by
$$
 C_l=R_l\prod_{h=-l}^l(qh+1),\qquad R_l=\prod_{p\mid q}p^{v_p(l!)}\le q^l.
$$
After grouping, write the scaled sum as $A_l(X)+B_l(X)(1+X)^{1/q}$. For node $i$ or $i+1/q$ the coefficient of the corresponding power of $1+X$ is, up to sign,
$$
 \frac{q^{l+1} R_l}{i!(l-i)!}\prod_{h\in I}(qh+1),
$$
where $I$ is the complement in $[-l,l]\cap\mathbb Z$ of $[-i,l-i]$ or $[i-l,i]$ respectively. The two remaining intervals have lengths $i,l-i$ in some order. For every prime $p\nmid q$, any $s$ consecutive factors contain at least $\lfloor s/p^j\rfloor$ multiples of $p^j$ for every $j\ge1$. This cancels the denominator away from $q$. The factor $R_l$ handles all other primes.

Both polynomials thus have integer coefficients and degree exactly $l$. The sum of the absolute coefficients of either is at most
$$
 2^l q^{2l+1}(ql+1)^l\, 2^l/l! \le (64q^3)^{l+1}.
$$
Use $\sum_i1/(i!(l-i)!)=2^l/l!$ and $l!\ge(l/e)^l$ for $l\ge1$. This removes a factor growing like $l!$ in the earlier scale.

The formal order at zero is exactly $2l+1$, by interpolation of $\binom{\lambda}{j}$ at degree $j$. Also $B_l(0)\ne0$. Otherwise both constant terms vanish and division by $X$ leaves an impossible order at least $2l$ for the $2l$ nodes of degree $l-1$, by invertibility of the evaluation matrix of the binomial basis. At $l=0$ the claim follows directly. Thus for $l\ge1$ the polynomial $A_lB_{l-1}-A_{l-1}B_l$ is a nonzero multiple of $X^{2l-1}$, by comparing the two orders and the degree.

## 4. Growing or bounded ratio of the first moving indices

For $2l+1\le b/a$ we have $z^{2l+1}\mid b!$ by the multinomial coefficient. The [local interpolation argument](TWO_TAIL_EXPONENTS.md) applied to $W$ gives
$$
 M^{2l+1}\mid A_l(z)+W B_l(z).
$$
For growing $l$ this uses the binomial series directly, so no primes dividing the coefficients have to be removed.

Suppose first $b/a\to\infty$. Put $j=\lfloor(b/a-1)/2\rfloor$. At least one of the two forms with $l=j,j-1$ is nonzero by their determinant. For that choice,
$$
 (2l+1)\log M\le l\log z+\log W+O((l+1)\log(2q)).
$$
Now $l\sim b/(2a)$, $\log(2q)=O_C(\log a)=o(\log z)$, and (4) proves (3).

For bounded $b/a$, pass to a subsequence with limit $R\ge1$. Take $i$ with $2i<R\le2i+2$ and put $t=2i+1$. Use the modulus $\prod p^{\min(t v_p(a!),v_p(b!))}$ over the retained primes. By (4), the bound $v_p(a!)\le a/(p-1)$ and Legendre's formula with total weighted error $O_t(a)$, the logarithm of this modulus is $(\min(t,R)+o(1))\log z$. Indeed (4) and Legendre's formula give $\sum_{\mathrm{retained}}\log p/p\sim\log a$. The form is nonzero for large $a$, since the leading coefficients are nonzero integers, the coefficient bound is $z^{o(1)}$, and $W\ge M+1$. Thus
$$
 \log W\ge(\min(t,R)-i-o(1))\log z\ge(R/2-o(1))\log z.
$$
This proves (3) in both regimes. Subsequence extraction suffices, since any sequence violating (3) by a fixed margin has a subsequence in one of the two regimes.

## 5. The four-term consequence

Now let $b$ be the penultimate index. By [root_cut](../spectral/RootCut.lean) at the last index,
$$
 (0.392\log N-3.77)N<4.035\log2+2b\log N+0.93\log y.
$$
Hence $N/b\le250/49+o(1)$ when $k\to\infty$. The same argument works for arbitrary tails if $N/b$ is independently bounded, using that bound in place of $250/49$.

For bounded $N/b$, necessarily $a\to\infty$. Otherwise on a subsequence $c=1+a!>1$ is fixed, and a prime order in $c$ persists in the full sum for $b$ large, contradicting $k\to\infty$. For large $a$, $a!+1$ is not powerful by [powerful_cutoff](../spectral/Results.lean). If $b\ge3c+8$, then $c^3\mid b!$ and a prime of order one in $c$ persists, again impossible. Therefore $\log N\le\log c+O(1)$, which implies $\log a\ge(1-o(1))\log\log N$. From (2), $k\ll(\log c)^2\log^2(2k)$, so $\log k=O(\log a)$. We are in the range of (3) even for variable prime $k$.

Equation (1) yields the stated full exponent bound. More precisely $k\le(\log N/\log\log N)^{1+o(1)}$ for bounded $N/b$. For prime $k$, substitute $d=1$ in (3) to obtain
$$
 k\le (2+o(1))\frac{N\log N}{b\log a}.
$$
The value $500/49$ follows in the four-term case. For four-term sums with minimum greater than 1 the [two-tail theorem](TWO_TAIL_EXPONENTS.md) already bounds the exponents.

## Checks

Run **python -B -S -O experiments/growing_degree_controls.py**. The [script](../experiments/growing_degree_controls.py) checks the normalized integer weights against the old forms, coefficient sizes, consecutive determinants and the missing-prime-power residue criterion. The spectral ingredients have Lean proofs. The progression estimates, linear form input and asymptotic deductions here remain a paper argument.
