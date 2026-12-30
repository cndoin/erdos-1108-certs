# How much of a prefix is forced by a large exponent?

**Unconditional paper proof for review.** The finite prime comparisons
are checked in [Crossing.lean](../spectral/Crossing.lean). The analytic
bounds below use the Brun–Titchmarsh inequality. The number of terms
and the largest factorial are unrestricted.

## 1. Conclusions

Let $F=y^k$ be a positive binary factorial sum of minimum $m$.
Fix $0<\eta<1/4$ and suppose
$$
                 m^{1/4+\eta}\le k\le m .
$$
The upper restriction is automatic for large $m$ by the
[even-base estimate](OFFSET_DIVISORS.md). For every integer
$$
          m^\eta(1+\sqrt m/k)\le D\le k                                  \tag{1}
$$
consider the bits at offsets $0,\ldots,D-1$ from $m$.

* Some selected offset $\ell<D$ satisfies
  $D-\ell\ll_\eta D\log\log m/\log m$.
* At fixed $m,k,D$, the highest $O_\eta(D\log\log m/\log m)$
  of these bits determine **every lower bit**. In particular at most
  $2^{O_\eta(D\log\log m/\log m)}$ prefixes admit a continuation.
  For fixed $m,D$ this count also holds for the union over the
  indicated exponents satisfying (1), by summing over $k\le m$.
* Every such sum has at least
  $\gg_\eta (\log m)^2/\log\log m$ terms already below $m+k$.

Indeed $k/(1+\sqrt m/k)\ge \frac12\min(k,k^2/\sqrt m)
\ge m^{2\eta}/2$. Thus (1) covers $\gg_\eta\log m$ complete dyadic
scales. Equivalently, from $D=k$ iterate the first conclusion with
the new cutoff $D=\ell$ until below the range. Each step changes
$\log D$ by $O_\eta(\log\log m/\log m)$, proving the last claim.
This strengthens the fixed-ratio [required bands](ALL_POWER_BANDS.md)
in this range. It does not bound the number of completions or treat
small fixed exponents.

## 2. The missing part of the modulus

Put $A_j=(m+j)!/m!$, $P_D=\sum_{j<D}\epsilon_j A_j$, and let
$C$ be the least $k$-th power multiple of $m!$. A solution is
divisible by $C$ by [common completion](COMMON_POWER.md).
As $F/m!\equiv P_D\bmod A_D$, we have
$$
      M_D=\gcd(C/m!,A_D)\mid P_D,\qquad
      Q_D=A_D/M_D .
$$
We will show for $m^\eta\le D\le k\le m$ the more general inequality
$$
 \log Q_D\ll_\eta
      D\log\log m + m^{o(1)}(1+\sqrt m/k)\log m .                        \tag{2}
$$
This holds for the modulus itself, without assuming a solution.

For a prime $p$ write
$$
 a_p=v_p(m!),\qquad w_p=v_p((m+D)!),\qquad
 u_p=k\lceil a_p/k\rceil .
$$
Exactly $v_p(Q_D)=(w_p-u_p)_+$. For $p>m$ only primes in $(m,m+D]$
can contribute, once each. Their log cost is $O_\eta(D)$ by
[Montgomery–Vaughan, Theorem 2, (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf).
For $p\le m$ contributing to $Q_D$, we have $a_p\le u_p<w_p$,
$u_p\ge k$. By Legendre's formula with digit sum $s_p(m)$,
$$
 \quad b=(p-1)u_p/k\in\mathbb Z_{>0},\qquad
       m-s_p(m)\le kb < m+D,\qquad p-1\mid b .                          \tag{3}
$$
This is `crossing_divisor`. Two different methods will bound the number
of primes outside the small range.

## 3. Primes above $k$

For $k<p\le\sqrt m$ we have $s_p(m)=O_\eta(\sqrt m)$ since
$p>m^\eta$. Thus (3) allows $O_\eta(1+\sqrt m/k)$ different $b$.
Each contributes at most $\tau(b)=m^{o(1)}$ primes, uniformly since
$b\le2m$. The elementary divisor estimate is recalled
[here](OFFSET_DIVISORS.md#4-converting-divisor-counts-to-bounds-for-the-exponent).

For $\max(k,\sqrt m)<p\le m$ there are only $O(\sqrt m/k)$
possible positive multiples $u_p$ by $u_p<(m+D)/(p-1)$. Each
is used at most once. Here is the comparison, which works even
below $\sqrt m$. Suppose primes $p+2\le q$ have
$$
         v_p(m!)\le u < v_q((m+D)!),\qquad D\le u .
$$
Then $D(q-1)\le m+D$ by Legendre, so $Dq\le 2(m+D)$ and
$(m+D)p\le mq$. This implies $(m+D)/q^i\le m/p^i$ for every $i\ge1$.
Taking floors and summing gives a contradiction. These are
`legendre_compare` and `unique_crossing` in Lean.

All the primes in these two ranges exceed $D$. Each divides at
most one factor of $A_D$ and costs at most $\log(2m)$ including
multiplicity. This proves the second term of (2).

## 4. A weighted bound for shifted prime divisors

For every $1\le b\le 2m$,
$$
               \sum_{p-1\mid b}\frac{\log p}{p-1}\ll\log\log m.          \tag{4}
$$
Here and below $p$ in such sums denotes a prime. Put $Y=(\log m)^4$.
First remove $p$ with a prime power $d>Y$ dividing $p-1$.
There are $O(\log m)$ possible $d$, since every such $d$ divides
$b$ and their count is at most the sum of prime exponents of $b$.
Even summing over all integers $p=1+jd\le2m+1$ for each $d$ costs
$O((\log m)^3/Y)$ in total. The range $p\le 2Y^4$ costs
$O(\log Y)$ by the Chebyshev bound and partial summation.

For a dyadic interval $x<p\le2x$ with $x\ge Y^4$ the remaining
primes satisfy
$$
          \log(p-1)=\sum_{d\mid p-1,\ d\le Y}\Lambda(d),
$$
where $\Lambda$ is the von Mangoldt function. Square, sum and
apply [Montgomery–Vaughan, (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
to the progression $1\bmod[d,e]$, where brackets mean lcm.
The modulus is at most $Y^2\le\sqrt x$. Hence their count is at most
$$
 \ll \frac{x}{(\log x)^3}
           \sum_{d,e\le Y}\frac{\Lambda(d)\Lambda(e)}{\varphi([d,e])}
 \ll \frac{x(\log Y)^2}{(\log x)^3}.
$$
Indeed distinct prime bases cost at most
$(\sum_{d\le Y}\Lambda(d)/\varphi(d))^2=O(\log^2Y)$.
For the same base $r$, grouping the two exponents by their maximum
$a$ costs at most
$\sum_{r\le Y}(\log r)^2\sum_{a\ge1}2a/\varphi(r^a)
\ll\sum_{r\le Y}(\log r)^2/r\ll\log^2 Y$ by Chebyshev.
Multiplying the count by $O(\log x/x)$ and summing over dyadic $x$
costs $O(\log Y)$, proving (4).

## 5. Small primes and the digit consequences

For $p\le k$, $s_p(m)=O_\eta(k)$ uniformly. Use
$s_p(m)\le (p-1)(1+\log m/\log p)$, splitting at $p=\sqrt k$.
Thus only $O_\eta(1)$ integers $b$ arise in (3). Each has
$m^{o(1)}$ divisors. At a contributing prime,
$$
      (w_p-u_p)\log p\le (w_p-a_p)\log p
                     \le D\frac{\log p}{p-1}+\log(2m)
$$
by the floor differences in Legendre's formula. Sum with (4) for
each of the possible $b$. This finishes (2).

Under (1), $\log Q_D\ll_\eta D\log\log m$. If $\ell$ is the last
occupied offset below $D$, then $M_D\le P_D\le2A_\ell$ and
$m^{D-\ell}\le A_D/A_\ell\le2Q_D$. This proves the first conclusion.
Two admissible prefixes agreeing on their highest $t$ bits would
differ by a multiple of $M_D$ of absolute value at most
$2A_{D-t}$ for $t<D$. Choose $t=\lceil\log(3Q_D)/\log m\rceil$.
This bound is strictly below $M_D$, so factorial dominance gives
identical prefixes. This proves the second conclusion.

[Finite controls](../experiments/crossing.py) test 37,913 bands
including 21,512 contributing odd crossings through $m$, and 35,752
binary prefixes against a separate gcd construction. Only 49 pass
the divisibility test in this sample. No completion is inferred.
