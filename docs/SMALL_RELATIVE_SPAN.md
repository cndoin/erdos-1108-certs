# Factorial sums with small relative span

**Paper proof for review.** Use the [external truncated height hypothesis](SCALE_HEIGHT.md#height-input-and-verification-status), with the multiplicity argument based on [Pineda Montoya, Sections 5 and 6](https://hexagonmath.org/pdf/2612.02765v1#page=11). Consider nonempty signed sums $F$ of distinct positive factorials with maximum index $N\to\infty$, minimum $m$ and span $W=N-m$. There is **no bound on the number of terms**. Suppose
$$
             \frac{W\log N}{N}\longrightarrow c\in(0,\infty)
$$
and the indices rescaled by $(i-m)/W$ have a finite Hausdorff limit
$$
                          0=\nu_0<\nu_1<\cdots<\nu_k=1 .
$$
The rescaling matters since every $i/N$ tends to one. Put $\Gamma=\sum_{i=1}^k\mathbb Z\nu_i$.

* If $|F|$ is a $q$-th power, $q\ge2$ fixed, then $(\log q)/c\in\Gamma$.
* If $q\ge3$ then also $\pi\cot(\pi/q)/(qc)\in\Gamma$. In particular **algebraic limiting positions exclude every exponent at least three**, even in union. For squares they force $c$ to be transcendental.
* For two rescaled positions a square requires $c=\log 2$. More generally this holds when the [graph of support edges with no interior support point](SCALE_VERTICES.md#2-vertices-and-edges) connects the extremes. Under that connectivity assumption powerfulness alone forces $1/2\le c\le1$.

These deductions retain primes through $m$ in the bookkeeping. A prime of order one in $|F/m!|$ need not have order one in $|F|$.

## 1. Lower bound for the span

A powerful $|F|$ with $m>N/2$ satisfies
$$
                 \log |F/m!|\ge\vartheta(m)-\vartheta(m/2)
                                  =(1/2+o(1))m .
$$
Indeed every prime in $(m/2,m]$ occurs just once in $m!$ and must divide the quotient. As $|F|\le2N!$, this forces $W\gg N/\log N$. For $m\le N/2$ the same conclusion holds trivially. We can therefore assume
$$
              W\gg N/\log N,\qquad H_*=\log(N!/m!)\sim W\log N.       \tag{1}
$$
The equivalence follows by averaging $\log j$ over the last $W$ integers, between the full average $\log(N!)/N$ and $\log N$.

We need two estimates replacing the full-height error $O(N)$. Let $R_{m,N}$ be the product of the distinct prime divisors of $N!/m!$. Then
$$
             \log R_{m,N}\le\vartheta(W)+\log\binom NW
                     =O(W(1+\log(N/W)))=o(H_*).                       \tag{2}
$$
Indeed $N!/m!=W!\binom NW$. Even the log contribution with multiplicities above $W$ is bounded by the second term on the right.

For $0\le j\le W$ put $A_j=(m+j)!/m!$. Uniformly in $j$ we have
$$
 \sum_{p\le W}\left|v_p(A_j)-j/p\right|\log p=O(W).                   \tag{3}
$$
The floor differences in Legendre's formula count at most $\log N/\log p$ rows, each with error at most one on replacing it by $j/p^h$. The rows after the first contribute main terms at most $W/(p(p-1))$. The error summed against $\log p$ costs $O(\pi(W)\log N+W)=O(W)$ by (1). Orders above $W$ cost $o(H_*)$ by (2).

## 2. Transfer of the height argument

Assume (1) and suppose the normalized indices lie in nonempty groups $C_0,\ldots,C_k$ converging uniformly within each group to
$$
                         0=\nu_0<\cdots<\nu_k=1 .
$$
Write $a_i=\min C_i$, $B_i$ for the group sum and $b_i=B_i/m!$. Since the group widths are $o(W)$, we have
$$
                b_i=A_{a_i-m}D_i,\qquad \log|D_i|=o(H_*),
                  \qquad \log|b_i|=(\nu_i+o(1))H_* .
$$
Here the last estimate follows from $\log A_j\le j\log N$ with total deficit at most $W\log N-H_*=o(H_*)$. The log of the joint radical of all $b_i$ is $o(H_*)$ by (2). Every fixed integral character $u$ annihilating $(\nu_1,\ldots,\nu_k)$ has
$$
                     h\left(\prod_{i=1}^k (b_i/b_0)^{u_i}\right)=o(H_*).
$$
In (3) its linear combination of main terms has numerator $\sum u_i(a_i-m)=o(W)$ and $\sum_{p\le W}(\log p)/p=O(\log W)$.

These are exactly the small-height and prime-support estimates used to [split off the torus](SCALE_HEIGHT.md#1-a-torus-directly-from-factorials). In particular on an extracted generic subsequence there are finitely many distinct factors of $F/B_0$ with multiplicities $m_j\ge1$ and weights
$$
                       0<w_j\in\Gamma,\qquad \sum_j m_j w_j=1 .
$$
Indeed the weights are integral combinations of the $\nu_i$ in the chosen monomial coordinates. Write $G_j$ for the normalized factors. The arguments of [Sections 3 and 4](SCALE_HEIGHT.md#3-the-boundary-comparison) up to the estimate for the radical of the product of reduced numerators apply with $H_*$ in place of $H$. They only need the small support of the coordinates, genericity, the height bounds and $\log|b_0|=o(H_*)$.

Use the identity
$$
                       L=F/m!=b_0\prod_j G_j^{m_j}.
$$
Retain the primes of multiplicity one in the product of the numerators, excluding the support of $b_0$ and the denominators, but **do not remove primes below $N$**. The retained primes from the $j$-th numerator have total log weight $(w_j+o(1))H_*$ and each occurs in $L$ to exact order $m_j$. Together these prime orders already account for $(1+o(1))H_*=\log|L|+o(H_*)$ with multiplicities. The remaining contribution to $\log|L|$ is $o(H_*)$. The argument is on a generic subsequence as in the earlier proof. Deductions below involving only the given limits are independent of that extraction.

## 3. The cost of multiplying back by the factorial

For an integer $q\ge2$ and $1\le s<q$ put
$$
                \sigma_s=\sum_{n\ge0}
                    \left(\frac{1}{qn+s}-\frac{1}{qn+s+1}\right).
$$
By the prime number theorem,
$$
            \sum_{p:\ v_p(m!)\equiv s\bmod q}\log p
                                =(\sigma_s+o(1))N .
$$
For fixed $h\ge1$ the primes in $(m/(h+1),m/h]$ have order $h$ eventually and log weight $(1/h-1/(h+1)+o(1))m$. Retain $h$ up to a fixed large cutoff, bound the remaining primes by Chebyshev, then take the cutoff to infinity. Here $m/N\to1$.

If $|F|$ is a $q$-th power, $v_p(L)\equiv-v_p(m!)\pmod q$. Therefore for each $1\le s<q$ we have the exact limiting identity
$$
                  \sigma_s=c\sum_{j:\ m_j\equiv -s\bmod q} w_j.          \tag{4}
$$
In fact every prime in the preceding prime sum divides $L$, and the primes not accounted for by Section 2 have total log weight $o(N)$ since $H_*\sim cN$. Conversely each counted prime with the indicated order belongs to the prime sum. In particular $\sigma_s/c\in\Gamma$.

Two combinations have a useful closed form:
$$
 \sum_{s=1}^{q-1}s\sigma_s=\log q,\qquad
 \sum_{s=1}^{q-2}\sigma_s=\frac{\pi}{q}\cot\frac{\pi}{q}\quad(q\ge3).
$$
For the first, summing through $0\le n<M$ and telescoping gives the difference of harmonic numbers $H_{qM}-H_M$ (here $H_j$ denotes the harmonic number). For the second the summand in $n$ is $1/(qn+1)-1/(qn+q-1)$, so the result follows from the [cotangent partial fractions, DLMF 4.22.3](https://dlmf.nist.gov/4.22.E3).

If all $\nu_i$ are algebraic and $q\ge3$, these two combinations divided by $c$ are algebraic and nonzero. Their ratio forces $\log q/\pi$ to be algebraic since $\cot(\pi/q)$ is nonzero algebraic. This contradicts the [Gelfond–Schneider theorem](https://people.math.harvard.edu/~siu/math113/20_gelfond_scheider_theorem_on_transcendental_numbers.pdf#page=1): the value of $(-1)^{-i\log q/\pi}$ using $\log(-1)=i\pi$ would be the integer $q$ with an algebraic irrational exponent. For $q=2$ the membership $(\log 2)/c\in\Gamma$ forces $c$ transcendental when the positions are algebraic, by the [Hermite–Lindemann theorem](https://www1.cmc.edu/pages/faculty/lenny/papers/GNT_lecture_notes.pdf#page=142) applied to $\exp(\log 2)=2$.

The exponents are automatically bounded on this span scale. Every prime in $(m/2,m]$ requires order at least $q-1$ in $L$. Hence $(q-1)(\vartheta(m)-\vartheta(m/2))\le\log|L|$, giving $q\le 1+2c+o(1)$. This justifies extraction of a fixed exponent from any hypothetical sequence with varying exponents at least three.

## 4. Connected extreme vertices

If the extreme vertices are connected as in the [support graph argument](SCALE_VERTICES.md#2-vertices-and-edges), all the weight is carried by simple factors. This algebraic step applies before counting any primes. It includes two positions, and more generally rationally independent positive positions. Thus $m_j=1$ for every $j$. A square forces $c=\sigma_1=\log 2$ by (4). For $q\ge3$ equation (4) at $s=1$ would have zero right side and positive left side.

For powerfulness, Section 1 gives $c\ge1/2$ since $m\sim N$. The primes of order one in $L$ account for log weight $(c+o(1))N$, and every one of them must divide $m!$. This costs at most $\vartheta(m)\sim N$, giving $c\le1$. Without connectivity the same argument gives $c\sum_{j:m_j=1}w_j\le1$.

This argument leaves the possible critical widths themselves open. It also leaves sequences with infinitely many rescaled limiting positions. The [external height input was rebuilt separately](HEIGHT_REPLAY.md#local-result). Its use in this argument remains on paper.
