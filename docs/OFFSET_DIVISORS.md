# Many divisors from one exponent

**Paper proof for review.** Let $F=y^k$ be a sum of distinct positive-index factorials with minimum $m\ge2$, maximum $N$, and $y,k\ge2$. There is no bound on the number of terms. Use natural logarithms and put
$$
              B=\left\lfloor\frac{m-1}{k}\right\rfloor,\qquad
              J(m)=(\log\log m)\log\log\log m .
$$
As $m\to\infty$ we have
$$
            k\le m\exp\left(-\left(\frac{c}{\log2}-o(1)\right)J(m)\right).     \tag{1}
$$
The proof gives **$c=1$ unconditionally**, and **$c=2$ using the [external abc input](MULTIPLE_GAPS.md#2-the-higher-abc-input)**. Both bounds are stronger than $k=O_A(m/(\log m)^A)$ for every fixed $A$. In particular for every fixed $A$ and all even bases,
$$
                    k\ll_A \frac{\sqrt N}{(\log(2N))^A}.                 \tag{2}
$$
The statement is uniform in the exponent including composite values. It does not constrain $m=1$, where the base is odd.

## 1. Which primes give divisors?

Put $D=F/m!$. Suppose $h\ge3$, $h+1<p\le m$, $p$ is prime, $p\mid m+h$, and
$$
                          v_p(D)<v_p(m+h).                               \tag{3}
$$
Write $v=v_p(F)$ and $s_p(m)$ for the sum of base-$p$ digits. Then
$$
   1\le v_p(m!)\le v<v_p((m+h)!),\qquad k\mid v .
$$
If $s_p(m)\le k$, we claim
$$
                         p-1\mid B.                                     \tag{4}
$$
Indeed Legendre's formula gives
$$
       m-k\le m-s_p(m)\le(p-1)v\le m+h-(p-1)\le m-1 .
$$
The only multiple of $k$ in this interval is $kB$. Thus $(p-1)(v/k)=B$. The [Lean proofs](../spectral/OffsetDivisor.lean) give (4) and the cardinality bound for distinct primes satisfying it.

It suffices to prove (1) when $k\ge m^{2/3}$. In that case for $h=o(m)$ and (3),
$$
        (p-1)(k+1)\le (p-1)(v+1)\le m+h .
$$
Thus $p=O(m^{1/3})$ and $s_p(m)=O(m^{1/3}\log m)<k$ uniformly. This is why the digit-sum condition is automatic below.

## 2. Producing many distinct primes without a height estimate

Write $L=\log m$ and take $H=\lfloor L/(10\log L)\rfloor$. Use the offsets $3\le h\le H$ for which $m+h$ is even. These integers are composite and every prime factor is $\le m$ for large $m$.

Remove one offset of maximum $p$-adic order for each prime $p\le H+1$ that divides any of the integers under consideration, using the original list for each choice. This removes $o(H)$ offsets by the Chebyshev upper bound. On the remaining list the product of the parts supported on primes through $H+1$ divides $H!$. Indeed for any power $p^a$ occurring in the original list the removed maximum accounted for one multiple, leaving at most $\lfloor H/p^a\rfloor$ multiples. Thus this entire product is at most $\exp((1/10+o(1))L)$.

By the [shifted-digit calculation](TAIL_DIVISORS.md#2-the-tail-misses-many-divisors),
$$
          \gcd(D,m+h)\le |E_h|\le3(h-1)!\le m^{1/10+o(1)} .             \tag{5}
$$
In particular the part of $m+h$ supported on primes above $H+1$ cannot divide $D$. At each remaining offset there is at least one such prime satisfying (3). These primes are distinct since their sizes exceed the length of the interval. Thus $B>0$ and the number of divisors $\tau(B)$ satisfies
$$
                        \tau(B)\ge (1/2-o(1))H .                         \tag{6}
$$

## 3. More primes using abc

For any two of the even integers $u<w$ above, apply rational abc to $u+(w-u)=w$ after removing the gcd. This is the three-coordinate case of the [higher abc specialization](MULTIPLE_GAPS.md#2-the-higher-abc-input), with no exceptional polynomial. Both the gcd and $w-u$ are at most $H$. Taking a fixed sufficiently small error, say $1/20$, gives uniformly for large $m$
$$
          \log\operatorname{rad}(u)+\log\operatorname{rad}(w)
                      \ge 0.9 L .
$$
Consequently all but at most one of the original even integers have log radical at least $.45L$. At such an offset the primes through $H+1$ cost $O(H)=o(L)$ in the radical. The prime factors shared with $D$ cost at most $(.1+o(1))L$ by (5). Thus primes greater than $H+1$ missing entirely from $D$ carry at least $.3L$. They all satisfy (4) and cannot recur at another offset. Each has $\log p\le\log(B+1)$, whence
$$
                       \tau(B)\log(B+1)\gg H L.                        \tag{7}
$$
This is the only step using abc.

## 4. Converting divisor counts to bounds for the exponent

We record the required divisor estimate for completeness. For $b\to\infty$ and fixed $0<\eta<1$ split at $z=(\log b)^{1-\eta}$. The contribution to $\log\tau(b)$ from primes at most $z$ is $O(z\log\log b)$, since all exponents are $O(\log b)$. For the others use $a+1\le2^a$ and $\sum_{p>z} v_p(b)\le\log b/\log z$. Letting $\eta$ decrease to zero gives
$$
                  \log\tau(b)\le(\log2+o(1))\frac{\log b}{\log\log b}.
$$
In either case we may suppose $\log B\le4J(m)$, since a larger value already suffices for (1). By (6), or by (7) with this restriction, $\log\tau(B)\ge(c-o(1))\log L$ for the respective $c$. Therefore
$$
       \log B\ge\left(\frac{c}{\log2}-o(1)\right)\log L\log\log L .
$$
For the inversion first note $\log B\gg\log L$, so $\log\log B\ge\log\log L-O(1)$. Now $B\le m/k$ proves (1).

Finally every prime through $m$ divides $y$. By the lower Chebyshev bound $k m\ll k\log y=\log F\ll N\log(2N)$. For $m\ge N^{1/3}$ multiply by the bound $k/m\ll_A(\log m)^{-2A-1}$ from (1). For $m<N^{1/3}$ use the [finite estimate](EVEN_BASE.md) $k\le\max(253,m+2)$. This proves (2) with the unconditional input.

## 5. Finite checks

Run `python -B -S -O experiments/offset_divisors.py` to check the exact divisor rule on Legendre rows with all possible corrections $0\le v_p(D)<v_p(m+h)$ in the sample, and the small-prime product after removing one maximum per prime. These tests cover only the stated arithmetic steps.
