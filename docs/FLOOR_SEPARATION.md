# Separating tied weights by a single prime interval

**Paper argument under the [height input](HEIGHT_REPLAY.md), with one finite computational extension.** We address powers for any fixed number of initial groups, even with rational dependencies. In particular the test works with one independent relation, or with the first positive position above $1/(3q)$ regardless of the number of relations.

## 1. Setting and conclusions

As in [the thin prefix argument](THIN_PREFIX.md), use signed sums $F=B_0+\cdots+B_k+C$ with $k\ge1$ fixed, minimum $m=o(N)$, maximum $N\to\infty$ and total width of the $B_i$ equal to $o(N/\log N)$. In positions divided by $N$, the initial groups have distinct limits and the least position in the tail has limit $v$, where
$$
                   0=\nu_0<\nu_1<\cdots<\nu_k\le\tau=1/q<v .
$$
Assume $|F|$ a $q$-th power for fixed $q\ge2$. Set $U=\log N/\log\log N$ and define
$$
         s=\min\{n\cdot\nu>\tau:n\in\mathbb Z_{\ge0}^k\},
         \qquad T=\{n\in\mathbb Z_{\ge0}^k:n\cdot\nu=s\}.
$$
The notation for $s$ means the least value strictly above the cutoff. Each representation has length $|n|=\sum n_i\ge2$.

**Claim.** Under any one of the following conditions, $s>v$ and the bottom width satisfies $\liminf d_0/U^2>0$.

* The $\mathbb Q$-rank of the $k$ positions $\nu_i$ is at least $k-1$.
* There are at most three positive positions, by [the three-weight construction](THREE_WEIGHTS.md).
* The positive positions form an arithmetic progression of [four](FOUR_PROGRESSION.md) or more generally [one plus a prime through 17](PROGRESSION_ENDPOINTS.md) positions.
* There are at most three representations of $s$, or a unique representation of greatest length.
* The least positive position satisfies $\nu_1>1/(3q)$.
* After scaling to integers, the positions and target $s$ meet the [maximal length offset criterion](OFFSET_DIRECTION.md). For example, the weights may contain every integer from their minimum $a$ through $2a-1$.
* With the finite computation of Section 4, all $\nu_i$ are positive integer multiples of $s/V$ for some integer $2\le V\le64$.

In particular these cases all exclude an unbounded sequence when the bottom group has width $o(U^2)$. There is no condition on the tail after its least position. The assertion $s>v$ uses only the thin initial widths, before imposing the stronger bound on the bottom width.

## 2. An interval test

Call $u$ regular if none of $us,u\nu_i$ are integers. For $n\in T$ put
$$
                 f_u(n)=\sum_i n_i\lfloor u\nu_i\rfloor .
$$
It suffices to have a regular real $u$, **of either sign**, such that
$$
        f_u\text{ has a unique minimum on }T,\qquad
                  \min_T f_u<\lfloor us\rfloor .                       \tag{1}
$$
For $|T|>1$ the second condition follows from the first since each floor sum is at most the floor of the sum.

One can take $u$ arbitrarily large and positive. Indeed choose unbounded positive integers $l$ with $l\nu_i$ simultaneously approaching integers $b_i$. For instance, take differences of widely spaced terms of a converging subsequence on the unit torus. For large such $l$, $\lfloor(u+l)\nu_i\rfloor=\lfloor u\nu_i\rfloor+b_i$. The integers $n\cdot b$ for $n\in T$ are all within $o(1)$ of $ls$ and therefore coincide. Regularity also gives the same shift for $\lfloor us\rfloor$. Thus (1) persists.

Use the polynomial $S(X)=P(X)^q-1-\sum X_i$, with $P$ the [truncated multinomial root](PREFIX_POWERS.md). We have $C/B_0=S(x)$ eventually for $x_i=B_i/B_0$. All nonzero terms of $S$ have weight at least $s$, and those of weight $s$ have support **exactly** $T$. Indeed the first omitted terms of the formal expansion have that support, and at this weight the difference of powers multiplies their coefficients by $-q$.

Suppose $s\le v$. Choose $u$ as large as necessary in (1) so the finitely many higher-weight terms all have floor sums strictly above the minimum on $T$. Perturb within the same open interval to avoid an integral $uv$ as well. At clean primes with $N/p$ in a sufficiently small open interval around $u$ the unique minimum is the exact order of $S(x)$, by [the prime number theorem argument](THIN_PREFIX.md#1-what-the-prime-intervals-see). Yet the order of $C/B_0$ is at least $\lfloor uv\rfloor\ge\lfloor us\rfloor$. This is a contradiction. Hence $s>v$, and [the consecutive-divisor bound](TAIL_DIVISORS.md#1-a-polynomial-identity-with-excess-weight) applies to $S$.

## 3. Analytic separation criteria

* For a unique longest word, take $u<0$ sufficiently close to zero. The floor sums are $-|n|$ and $\lfloor us\rfloor=-1$.
* If $T$ lies on an affine line and has at least two elements, let $d$ be the difference of two of them. The function $\sum d_i\lfloor u\nu_i\rfloor$ is nonzero somewhere. For the largest $\nu_j$ with $d_j\ne0$, take $u$ just above $1/\nu_j$. Only that coordinate among those with nonzero $d_i$ has become nonzero. Thus the linear functional is nonconstant on the line and has a unique minimum on the finite set. This covers rank at least $k-1$, since the rational relation space then has dimension at most one.
* For exactly three words with at least two of maximal length, choose two of maximal length and a regular $u$ distinguishing them as above. If the minimum is tied, the third word ties the lower of those two. The higher one uniquely maximizes $f_u(n)+|n|$ since its length is maximal. Now use $-u$, for which $f_{-u}(n)=-f_u(n)-|n|$.
* If every word has length two, take the smallest possible largest summand $a$ among the pairs. There is a unique pair attaining it, since the other summand is determined by $s-a$. Just below $u=1/a$ its floor sum is zero and every other pair has positive floor sum. If $\nu_1>1/(3q)$, the least omitted weight $s$ is at most $3\nu_1$. Equality gives a unique longest word using three copies of $\nu_1$, and otherwise every word has length two.

## 4. Exhaustive computation on integer grids

Scale $s$ to $V$ and the positive positions to a subset of $\{1,\ldots,V-1\}$. The scaling is absorbed by an inverse change of $u$. Representations in $T$ now correspond to partitions of $V$ into allowed parts. A search for (1) only needs one period of $u$. Between consecutive breakpoints $j/d$ with $1\le j\le d\le V$ all floor values are constant. Immediately to the left of $j/d$, a part $x$ costs $\lfloor(jx-1)/d\rfloor$. The target costs $\lfloor(jV-1)/d\rfloor$.

Run `python -B -S -O experiments/floor_separation.py`. The [script](../experiments/floor_separation.py) uses unbounded integer arithmetic and the following two finite reductions.

1. In increasing order of parts $x$, update each total $y=x,\ldots,V$ using the better of the existing solution and the solution for $y-x$ with an extra $x$. Equal costs add their counts. This counts partitions without order, since the two classes are distinguished by use of $x$. The program also retains the support of a minimizing partition. The initial empty total has a unique solution and the sentinel cost $V+1$ exceeds every attainable cost.
2. A node represents all allowed sets between a required set and a permitted set. If the permitted parts cannot represent $V$, the entire node is vacuous. Otherwise find a strict witness for the permitted set. Every subset containing the winning support keeps that witness. All remaining subsets are split by the **first** omitted optional member of that support, requiring the preceding members. This is a disjoint partition and each recursive call drops a permitted part.

The run through $V=64$ covered $2^{64}-2$ pairs of target and subset in 144,942 nodes including 48,328 unrepresentable leaves. The program checks the covered subset count separately at each target. Through $V=10$ it also compares the optimizer with explicit partition lists at every breakpoint, giving 28,132 comparisons. This computational result has no implication for arbitrarily large $V$ without a further proof. It verifies a finite combinatorial ingredient, independent of the external height theorem.
