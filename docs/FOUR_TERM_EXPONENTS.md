# Explicit exponent lists with four factorials

For the subfamily $a\ge N/(\log N)^{1-\epsilon}$ with $\epsilon>0$ fixed, the [slow-ratio proof](SLOW_RATIOS.md) leaves only $k=2,4$. The bounds below also treat smaller $a$.

Consider $1+a!+b!+N!=y^k$ with $1<a<b<N$, $k\ge2$. The following restrictions are asymptotic. They bound the **full** exponent $k$, including its prime-power factors.

**Claim.** Fix one of the four values of $\alpha$ in the table. Along any sequence of solutions with $N\to\infty$ and $\liminf \log a/\log N\ge\alpha$, all sufficiently late exponents divide at least one of the integers in the last column. In particular this applies to $a\ge N^\alpha$ when $\alpha<1$. The row $\alpha=1$ includes $a\ge N/(\log N)^C$ for every fixed $C$.

| $\alpha$ | Number of possible $k\ge2$ left by the test | Maximal elements under divisibility |
|---:|---:|---|
| $1$ | 83 | 26, 39, 192, 264, 432, 1440, 5040 |
| $3/4$ | 106 | 17, 264, 312, 600, 2160, 2880, 5040 |
| $1/2$ | 166 | 69, 92, 234, 384, 408, 456, 624, 648, 792, 2640, 2880, 3600, 4320, 10080 |
| $1/3$ | 236 | 352, 456, 552, 696, 744, 816, 1224, 1296, 3600, 4320, 5760, 6720, 7920, 9360, 10080, 15120 |

These are necessary conditions. No existence for the listed divisors or effective threshold in $N$ is asserted.

## An inequality at every divisor

The [spectral estimates](../spectral/README.md) give $N/b=O(1)$ by the powerful bound at the last index. The [growing-degree theorem](GROWING_DEGREE.md) now bounds $k$, since $N\log N/(b\log a)$ is bounded. If infinitely many terms of the sequence violate the table, pass to a subsequence with one fixed violating $k$.

The two spectral cut bounds at the last index, using $\log y\le(\log2+N\log N)/k$, imply
$$
 \limsup N/b\le L(k):=\frac{2000}{\max(92,392-930/k)}.
$$
Fix $d\mid k$, and put
$$
 \delta=\prod_{\substack{p\text{ prime}\\v_p(d)<v_p(k)}}
       \left(1-\frac{1}{p^{v_p(d)}(p-1)}\right).
$$
We claim
$$
 \boxed{\quad\alpha\,\frac{k}{d}\left(\delta-\frac12\right)\le L(k).\quad} \tag{1}
$$
The cases $d=k$ or $\delta\le1/2$ are automatic. Otherwise put $q=k/d>1$ and $W=y^d$. The retained primes $\ell\le a$ are those with $\ell\nmid k$ and $\gcd(k,\ell-1)\mid d$. The Chinese remainder theorem gives the displayed fraction $\delta$ of reduced classes modulo $k$. By the prime number theorem in fixed progressions, the product $M$ of their full powers in $z=a!$ satisfies $\log M=(\delta+o(1))\log z$. We have $W\equiv1\bmod\ell$ at these primes and $W^q=1+z+V$ with $b!\mid V$.

We show that
$$
 \log W\ge (\delta-1/2-o(1))\, b\log a.
$$
If $b/a\to\infty$, apply the [consecutive forms and coefficient bound](GROWING_DEGREE.md#4-growing-or-bounded-ratio-of-the-first-moving-indices) with the present $M$. At least one of the two forms of degrees $\lfloor(b/a-1)/2\rfloor$ and one less is nonzero. For its degree $l\sim b/(2a)$, $(2l+1)\log M\le l\log z+\log W+O_k(l+1)$, as required.

If $b/a\to R<\infty$, use the [clipped prime orders](TWO_TAIL_EXPONENTS.md) with $2i<R\le2i+2$. Here $W\to\infty$ and the polynomials have fixed coefficients. Divisibility and the nonvanishing argument give
$$
 \log W\ge\big(\delta\min(2i+1,R)-i-o(1)\big)\log z.
$$
The coefficient before the error is at least $(\delta-1/2)R$. This is immediate for $R\le2i+1$. On $[2i+1,2i+2]$ the difference is smallest at the right endpoint, where it is $1-\delta\ge0$. These two cases suffice by subsequence extraction. Combining the estimate with $k\log W\le d(\log2+N\log N)$ proves (1).

## Finite enumeration

If (1) fails at exponent $e$ and divisor $d$, it fails at every multiple $k=he$ with divisor $hd$. Indeed, the primes indexing the product are unchanged and all the exponents in its denominators can only increase. The ratio $k/(hd)=e/d$ is unchanged, and $L(k)\le L(e)$.

For a prime power $e$ dividing $k$, use (1) at $e$. For powers of 2 from 8 on take $d=4$, so $(e/d)(\delta-1/2)=e/16$. For powers of 3 from 9 on take $d=3$ to get $e/9$. For powers of $p\ge5$ take $d=1$ to get $e(p-3)/(2(p-1))\ge e/4$. Consequently every possible prime power is at most $\max(24,16L(24)/\alpha)$. For primes at least 5 use the smaller bound with 4 in place of 16.

The [verifier](../experiments/four_term_exponents.py) first prunes by divisibility using exact fractions. It then checks every combination of individually surviving prime powers by integer arithmetic, with no composite-divisor pruning. For $\delta=u/v$ and $\alpha=A/B$, the integer test is
$$
 A(2u-v)\max(92k,392k-930)\le4000Bdv.
$$
Both passes agreed on every surviving exponent. The second pass tested 447, 1,343, 7,679 and 30,719 combinations respectively. It also reconstructs each complete list from its maximal elements.

~~~sh
python -B -S -O experiments/four_term_exponents.py
~~~

This deduction uses the two paper arguments linked above, the kernel-checked spectral results, and a finite integer calculation. The complete table is not a Lean theorem.
