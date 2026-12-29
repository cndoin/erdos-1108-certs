# Prime orders after deleting lower factorials

**Paper proof for review.** This uses the [same truncated height input](CLUSTER_GRID.md#2-a-uniform-bound-inside-one-progression) as the short-interval bound. It applies to each individual word, including words with a dense set of indices. There is no randomness assumption.

## 1. The suffix theorem

Let $I$ be any nonempty set of positive indices with largest index $n$. For $i\in I$ set
$$
 B_i=\sum_{j\in I,\ j\ge i} j!,\qquad U_i=B_i/i!,\qquad H_i=\log(n!/i!).
$$
Given a finite set $S$ of primes, write
$$
 R_S(a)=\prod_{p\notin S,\ p\mid a}p,\qquad
 P_S(a)=\prod_{p\notin S,\ v_p(a)=1}p .
$$
Fix $0<\epsilon<1$ and $C\ge0$. For **every** $T>0$ and every $S$ of weight $\sum_{p\in S}\log p\le CT$, we have
$$
 \#\{i\in I:T\le H_i\le 2T,\quad
                  \log P_S(U_i)<(1-\epsilon)H_i\}
          = O_{\epsilon,C}(1).                                          \tag{1}
$$
The implied constant is independent of $I,n,T,S$. In particular $S$ may be chosen after seeing the entire word, but the same $S$ must work for all starts being counted. The statement concerns occupied starts. Moving a cut through a gap without changing the suffix does not produce additional values.

## 2. A cluster bound with shared excluded primes

If a set of positive integers in $[X,2X]$ has diameter at most $X^{1-\rho-\delta}$, each has $R_S(a)\le X^\rho$, and the excluded primes have total log weight at most $C\log X$, the set has size $O_{\rho,\delta,C}(1)$. Here $0\le\rho<1$ and $0<\delta<1-\rho$.

In the [product of projective lines proof](CLUSTER_GRID.md#2-a-uniform-bound-inside-one-progression) set $M=g=1$. At the boundary a prime in $S$ is counted at most **once for the entire tuple**, since the count is truncated for the reduced union. The upper bound for the counting function becomes $(C+k\rho)\log X+O(1)$. Choose $k$ so that $(k-1)\delta>\rho+C$, then choose the ample-height error sufficiently small. The same exceptional polynomial and Cartesian product argument proves the claim. The dimension is fixed before varying $X$ or $S$.

## 3. Proof of (1)

Use the integer relations
$$
                 R_S(a)^2\mid aP_S(a),\qquad
                 R_S(ab)\mid bR_S(a)
$$
for $a,b>0$. They follow prime by prime, and are the Lean theorems [fresh_square and fresh_scale](../spectral/FreshSimple.lean). In particular an exceptional start in (1) has
$$
             \log R_S(U_i)\le (1-\epsilon/2)H_i+\tfrac12\log 2
$$
by $U_i\le 2\exp H_i$.

Split $[T,2T]$ into at most $\lceil 16/\epsilon\rceil$ intervals of length at most $\epsilon T/16$. In any interval containing exceptional starts, let $u$ be the smallest such index, $H=H_u$, $X=n!/u!$. Use the common normalization $A_i=B_i/u!$ for the exceptional starts in this interval. These are distinct integers in $[X,2X]$. Since $A_i=(i!/u!)U_i$,
$$
 \log R_S(A_i)\le H-H_i+(1-\epsilon/2)H_i+\tfrac12\log2
            \le (1-\epsilon/4)H+\tfrac12\log2 .
$$
Also $0\le A_u-A_i<i!/u!\le\exp(\epsilon T/16)$, since the sum of all positive factorials below $i$ is smaller than $i!$. Thus for large enough $T$ the cluster bound applies with $\rho=1-\epsilon/8$, $\delta=\epsilon/16$, and $CT\le C\log X$. Bounded $T$ costs only a bounded number of indices by $H_i\ge(n-i)\log2$. This proves (1), including intervals of small absolute width in the indices.

## 4. Consequences for single words

* On any range $H_i\ge c\log(n!)$ with fixed $c>0$, all but $O_{\epsilon,c}(1)$ occupied starts have a product of order-one primes **above $n$ and coprime to the full sum** of log weight at least $(1-\epsilon)H_i$ in $B_i$. Take $S$ to contain the primes through $n$ and all prime divisors of the full sum. This costs $O(\log(n!))$ in total. Use the bounded number of dyadic intervals in that range. Above $n$ the orders in $B_i$ and $U_i$ coincide. For each of these primes the omitted prefix is a unit. If the full sum is a $q$-th power, the prefix must be a nonzero $q$-th power residue at every one of them.
* Even if $H_i$ is only bounded below by $cn$ for a fixed $c>0$, one can exclude all primes through $n$ using $\vartheta(n)=O(n)$. The cost is $O_{\epsilon,c}(1)$ exceptional starts per dyadic range. No such exclusion of all small primes is asserted for $H_i=o(n)$.
* For **each** word the number of occupied starts $i$ for which $B_i$ is powerful is $O(\log\log(3n))$. Indeed these starts require $H_i\gg n$ for large $n$. If $i\le n/2$ this is immediate. Otherwise each prime in $(i/2,i]$ occurs once in $i!$ and must divide $U_i$, so $H_i+\log2\ge\vartheta(i)-\vartheta(i/2)\gg n$ by the prime number theorem. Apply the preceding conclusion with $\epsilon=1/2$ over $O(\log\log(3n))$ dyadic ranges up to $\log(n!)$. The same bound applies to perfect-power suffixes.

A single powerful sum could be the only exceptional start. Thus (1) alone does not exclude an infinite sequence of solutions to either question.

## 5. Verification scope

Run `python -B -S -O experiments/suffix_support.py` to check factorial sums through maximum 12. The checks include both divisibilities, changes of normalization, distances between suffixes, and coprimality with the full sum and the omitted prefix. These computations and the finite Lean statements do not prove the asymptotic height argument.
