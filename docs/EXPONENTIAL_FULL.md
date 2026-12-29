# Exponential bound for factorial sums with large prime orders

Let $S$ range over **all nonempty subsets** of $\{1,\ldots,N\}$ and write $F(S)=\sum_{i\in S}i!$. We impose no bound on the number of terms and no condition at primes $p\le N$.

## Weighted theorem

Let $P_i(X)=\prod_{p>N,\ v_p(X)=i}p$ for $i=1,2$. Put
$
 E_N(X)=\tfrac72\log P_1(X)+\log P_2(X).
$
In Lean this is written as $2.5\log P_1+\log(P_1P_2)$ using the two squarefree products in [LowOrders.lean](../spectral/LowOrders.lean). For $N\ge2000$ and $L\ge0$,
$
 \boxed{\#\{S:E_N(F(S))\le L\}\ \le\ \tau(N!)\,2^K},\qquad
 K=\left\lceil\frac{648N\log N+966N+250L}{671\log N}\right\rceil .
$
This is theorem `weighted_count` in [CompletionCount.lean](../spectral/CompletionCount.lean). Here and below $\tau$ counts positive divisors. With $L=\theta N\log N$ the exponent of 2 is at most
$
 \frac{648+250\theta}{671}N+O(N/\log N).
$
This saves an exponential factor for $0\le\theta<23/250$. The exponent for 3-full sums is at most $(648/671)N+O(N/\log N)$. For powerful sums we have $P_1=1$, so apart from at most the stated number of subsets every powerful value has $P_2>N^{\theta N}$. The exception is counted relative to **all subsets**, without asserting that any positive fraction of powerful sums satisfies this conclusion.

### Weighted collision inequality

For $0<U<V\le 2N!$ with $U\equiv V\bmod n!$, $1\le n\le N$, write $X=V-U=n!D$, $R=N^{N-n}$. Then $VD\le 2RX$ and $D\le 2R$. For the primitive triple obtained by removing the gcd from $X,U,V$, let $A$ be the normalized difference and let $J,C$ be the other two values in either order. Outside the primes dividing $(\prod_{p\le N}p)D$, cancellation changes no orders. The [local estimate](../spectral/TruncatedHeight.lean) charges a simple prime of $J$ at $1/2$, a simple prime of $C$ at $2/3$, and a double prime of $C$ at $1/3$, in units of $\log p$. All higher orders are free.

Multiplying the inequality by three and averaging the two orientations gives [WeightedPair.lean](../spectral/WeightedPair.lean):
$
 .092\log A < 3.598N+1.592\log D+82+\log R+\frac{E_N(U)+E_N(V)}2.
$
Here $1.592=3(0.864)-1$. The subtraction of one uses $D\max(A,J,C)\le2RA$ before bounding $\log D$. If both costs are at most $L$, the [gcd calculation](../spectral/WeightedGcd.lean) yields
$
 23n\log N<23\log\gcd(U,n!)+943N+648(N-n)\log N+250L.
$
For $n>K$ it follows that $\gcd(U,n!)>2N^{n-K}$. The common-divisor argument below now applies without any further hypothesis on the prime orders.

## Earlier one-sided bound

Suppose every prime $p>N$ dividing $F(S)$ has multiplicity at least two. Put
$$
 W(S)=\prod_{\substack{p>N\\v_p(F(S))=2}}p.
$$
For $N\ge2000$ the number of these sets with $\log W(S)\le L$ is at most
$$
 \boxed{\tau(N!)\,2^K},\qquad
 K=\left\lceil\frac{898N\log N+966N+648L}{921\log N}\right\rceil
 \quad (L\ge0).
$$
Here $\tau$ counts positive divisors and logs are natural. The finite inequality, including the count of subsets, is proved in [CompletionCount.lean](../spectral/CompletionCount.lean) for every natural $K$ meeting the threshold. The constants are conservative. For small $N$ the bound can exceed $2^N$.

For fixed $0\le\theta<23/648$ and $L=\theta N\log N$, this gives
$$
 2^{((898+648\theta)/921)N+O(N/\log N)}.
$$
In particular the number of **3-full** sums is at most $2^{(898/921)N+O(N/\log N)}$. Even the weaker condition of being 3-full only above $N$ suffices. This gives an exponential saving relative to all subsets. For powerful sums outside the exceptional family one has $W(S)>N^{\theta N}$. We have no lower bound here on how many powerful sums exist.

### The one-sided collision inequality

Suppose $0<U<V\le 2N!$, $U\equiv V\pmod{n!}$ for $1\le n\le N$, and $U,V$ satisfy the prime conditions above. Write $d=\gcd(U,n!)$ and $w=W(V)$. By the [completion height proof](../spectral/CompletionGap.lean) there is a positive integer $A$ with $n!\mid AU$ and
$$
 .092\log A < 3.598N+2.592\log w+84+3.592(N-n)\log N.
$$
Since $n!\mid\gcd(AU,A n!)=Ad$ and $n\log N-N\le\log(n!)$, this gives
$$
 23n\log N < 23\log d +943N+898(N-n)\log N+648L.
$$
When $n>K$, use $898N\log N+966N+648L\le921K\log N$ and $n\ge K$ to obtain
$$
 \log d>(n-K)\log N+N,\qquad d>2N^{n-K}.
$$
See [CompletionGcd.lean](../spectral/CompletionGcd.lean).

## Counting by a common divisor

Group the sets by $D=\gcd(F(S),N!)$. In a single group choose the **least** $n\ge0$ for which the residues of its sums modulo $(n+1)!$ are pairwise distinct. This exists with $n\le N$ since every lower digit sum is smaller than the next factorial and distinct subsets yield distinct integers. Both facts follow inductively by separating the largest digit. Empty and singleton groups have $n=0$.

If $n\le K$, the digits $1,\ldots,n$ determine the residue, giving at most $2^K$ choices. Otherwise two different values $U<V$ in the group agree modulo $n!$. Apply the collision inequality at this $n$. The resulting $d$ divides both $n!$ and $D$, hence **every** value in this group is divisible by $d$.

Set $j=n-K$. Keep just the $K$ digits at $j+1,\ldots,n$. Two members with the same retained digits have lower sums congruent modulo $d$, since higher terms are multiples of $(n+1)!$. Each lower sum is between zero and $2j!\le2N^j<d$. They agree as integers. The complete residues modulo $(n+1)!$ therefore agree, forcing the two members to coincide. There are at most $2^K$ members per group and at most $\tau(N!)$ groups.

## Divisor factor

This last asymptotic estimate is given on paper. By Legendre's formula,
$$
 \log\tau(N!)\le\sum_{p\le N}\log(3N/p)
  =\pi(N)\log 3+\int_2^N\frac{\pi(t)}t\,dt=O(N/\log N).
$$
Indeed $1+v_p(N!)\le1+N/(p-1)\le3N/p$. The elementary upper bound $\pi(t)\ll t/\log t$ follows by counting primes above $\sqrt t$ in the primorial, whose log is $O(t)$ by the binomial coefficient bound. Split the integral at $\sqrt N$, using $\pi(t)\le t$ on the first part.

The estimate leaves sums with a large product of prime divisors of order two unrestricted. In particular it does not prove finiteness for squares, for powerful sums, or even for 3-full sums.

## Checks

Run `python -B -S -O experiments/completion_count_controls.py` to check the digit encoding for all 131,054 nonempty words across $1\le N\le16$, using the exact low-digit maximum. Of 1,076 groups, 1,045 are nonsingletons with at least one low digit discarded. The script also checks 289 prime order pairs. These small inputs test the encoding and arithmetic only. The bound for $N\ge2000$ is proved in Lean.
