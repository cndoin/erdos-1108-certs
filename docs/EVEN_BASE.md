# Exponent bounds for even bases

Let $F=\sum_{i\in I}i!=y^k$, where $I$ is a nonempty finite set of positive integers, $m=\min I$, $N=\max I$, $y,k\ge2$. An even base is equivalent to $m\ge2$. Every prime through $m$ divides $y$, since $m!\mid F$. No assertion about powers with $m=1$ follows from that fact.

The [asymptotic divisor argument](OFFSET_DIVISORS.md) gives an additional bound $k\ll_A\sqrt N/(\log(2N))^A$ for every fixed $A>0$.

## 1. Sharp order at minimum two

For **every** positive word with minimum 2, even without a power assumption,
$$
                   v_2(F)\le254,
$$
and equality occurs. For a power this gives $k\le253$. Indeed $F\equiv2\bmod3$ is not a square, so $k$ is odd. These results are checked by [minimum_two_order, minimum_two_sharp and minimum_two_power](../spectral/MinimumTwo.lean). The sharpness claim concerns the order. The example need not be a perfect power.

The upper certificate starts with prefix $a=2$ and next factorial $j!=3!$. At a node the remaining terms are multiples of $j!$, so divisibility by $2^{255}$ requires
$$
                       \gcd(2^{255},j!)\mid a .
$$
After testing this, branch to $a$ and $a+j!$ and increase $j$ by one. There are no survivors at the test with $j=256$. Lean proves by induction that a multiple with **any finite suffix** would pass every step and checks the Boolean computation with the kernel. It also checks a list of 119 distinct indices from 2 to 254 whose sum is $2^{254}\bmod 2^{255}$. A separate [integer recurrence](../experiments/minimum_two.py) carries only the prefix divided by the 2-part of the next factorial.

## 2. A finite bound at every other even minimum

Here and below the proofs are on paper. For every $m\ge3$,
$$
                     k < v_2((m+4)!)\le m+3.                         \tag{1}
$$
Suppose otherwise. For any prime $p\le m$, $v_p(F)\ge k\ge v_p((m+4)!)$ by Legendre's formula. Hence $D=F/m!$ is divisible by the part of $(m+1)\cdots(m+4)$ supported on primes through $m$.

If $m+1$ is composite, it divides that part and $D\equiv1\bmod(m+1)$, a contradiction. Thus $m+1$ is prime, $m$ is even and $m\ge4$. All prime factors of $m+4$ are at most $m$, so $m+4\mid D$. With $\epsilon_j$ the bit at $m+j$, reducing modulo $m+4$ gives
$$
              D\equiv1-3\epsilon_1+6\epsilon_2-6\epsilon_3 .
$$
The right side is nonzero modulo 3 and has absolute value at most 8. This rules out $m\ge6$. For $m=4$ we require $48=6\cdot8\mid D$. Reduction modulo 6 forces $\epsilon_1=1$, then $D/6\equiv 1+5\epsilon_2+35\epsilon_3\bmod8$. None of the four values is zero modulo 8.

In particular if $r$ is the least prime not dividing an even base $y$, then every admissible exponent is at most $\max(253,r+1)$, since $m\le r-1$. This gives an effective finite search for **each** even base. For instance $r\le251$ gives $k\le253$. The stronger [finite classifications](BASE_POWERS.md#5-removing-the-exponent-bound) also include specified odd bases.

Run `python -B -S -O experiments/minimum_two.py` for the independent sharpness witness and checks of all eight local bit patterns in (1) at $3\le m\le1000$.
