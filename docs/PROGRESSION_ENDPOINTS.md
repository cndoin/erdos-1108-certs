# Floor separation on longer arithmetic progressions

**Partition theorem, with an explicit finite computation.** Consider all $K+1$ positive real weights $a+di$ for $0\le i\le K$, $K\ge2$, $d>0$. For any representable target $V$, choose a greatest-length representation, with length $L$ and offset $R=\sum i n_i$. Then $V=aL+dR$. Write $r=R\bmod K$.

There is an open interval of $t$ on which a unique representation minimizes
$$
                         \sum n_i\lfloor(a+di)t\rfloor                 \tag{1}
$$
under any of the following conditions.

* $r=0$.
* $\gcd(r,K)=1$ and $a/d$ is irrational.
* $\gcd(r,K)=1$ and, on rescaling to coprime positive integers $a,d$, either $4a\ge K^2$ or $d\ge K$.
* $\gcd(r,K)=1$ and $K\le18$, using the finite check below.

In particular the result holds for **all** targets without a bound on the size of the weights when $K$ is prime and $K\le17$. The interval need not work for other targets. For $K\ge2$ there is no claim here for nonzero, noncoprime residues in general.

For [the application to powers](FLOOR_SEPARATION.md#1-setting-and-conclusions), use the positive initial positions as the weights and the first omitted weight as $V$. With multiple representations use (1) inside the open interval avoiding all breakpoints, including those of $V$. With a single representation use the longest-word test. This proves $s>v$ and the positive lower bound for the normalized bottom width in that setting. The application uses the external height theorem and the thin initial groups. The partition result itself uses neither.

## 1. A fixed-length calculation

Choose $1\le x<K$ with $rx\equiv-1\bmod K$ in the coprime case. For $r=0$ take $x=1$. Seek prices
$$
          h_i=p+fi+\lceil ix/K\rceil \qquad(0\le i\le K).               \tag{2}
$$
For length $L$ and total offset $R$ the minimum is
$$
                        pL+fR+\lceil Rx/K\rceil .
$$
It is attained by $\lfloor R/K\rfloor$ copies of offset $K$, one copy of offset $r$ if $r>0$, and zeros to reach length $L$. These fit since $R\le KL$. Each offset incurs the nonnegative integer penalty $K\lceil ix/K\rceil-ix$. The displayed representation has total penalty zero for $r=0$ and one otherwise. Since $x$ is coprime to $K$, only $0,K$ have zero penalty and in the coprime case only $r$ has penalty one. Thus the minimizer is unique.

If $a/d$ is irrational, $V$ determines $L,R$ uniquely. Prices (2) are realizable. At fractional parts $\{dt\}=x/K$ and $\{at\}=1-1/(2K)$ the formula holds with all prices away from breakpoints. These fractional parts can be approximated arbitrarily well by fixing the first and using density of integer multiples of $a/d$ modulo one. This settles the irrational case.

## 2. Prices anchored at the first weight

Now scale to coprime positive integers $a,d$. Any other length and offset have the form $L-jd,R+ja$ with $j\ge1$. We have $0\le R<a$, since otherwise $L+d,R-a$ is feasible by filling the new offset with as many copies of $K$ as possible and at most one remainder. For $R\le K$ use [the maximal-length offset construction](OFFSET_DIRECTION.md#1-statement), including $R=0$. Assume henceforth $K<R<a$.

For $r=0$ the same construction with offset $K$ works because no larger multiple of $K$ is present. We can now assume $\gcd(r,K)=1$ and $r>0$.

Let $B=ax\bmod K$ in $[0,K-1]$, $U=K-B$, and $c=a+Kd$. Then $rU\equiv a\bmod K$. We claim (2) gives a unique global minimum if either
$$
                   (K-r)B<a\quad\text{or}\quad rU<c .                 \tag{3}
$$

For the first condition put $\alpha=x/K-B/(aK)$. Choose $t_0$ with $at_0$ integral and $\{dt_0\}=\alpha$. This is possible since $a\alpha$ is an integer and $a,d$ are coprime. Take $t$ just below $t_0$. Write $p=at_0-1$ and $f=\lfloor dt_0\rfloor$. For $1\le i<K$, let $b_i=ix\bmod K$ in $[1,K-1]$. Then
$$
                 i\le(K-r)b_i,\qquad iB<a b_i ,
$$
using the congruence $(K-r)x\equiv1\bmod K$. Thus $\lceil i\alpha\rceil=\lceil ix/K\rceil$, also true at $i=0,K$ since $B<a$. Left limits give (2). Here $a f-dp=d-a\alpha$. Passing to any shorter length $L-jd$ adds at least
$$
                   j(d+B/K)-1/K>0
$$
to the price by the fixed-length lower bound, since $\lceil Rx/K\rceil-Rx/K=1/K$.

## 3. Prices anchored at the last weight

Suppose the first condition fails and $rU<c$. Take $t_0$ with $ct_0$ integral and
$$
                         \{dt_0\}=\alpha=x/K+U/(cK).
$$
This uses $\gcd(c,d)=1$ and integrality of $c\alpha$. Then $\{at_0\}=1-U/c$. Put $p=\lfloor at_0\rfloor$, $f=\lfloor dt_0\rfloor$. For $1\le i<K$, $K-i\le r b_i$ by the same inverse congruence. Hence
$$
       \{at_0\}+i\alpha=1+ix/K-(K-i)U/(cK),\qquad (K-i)U<c b_i.
$$
Taking left limits again gives (2), including the endpoints where the expressions are $1-U/c$ and $1+x$. Now $af-dp=d-U/K-ax/K$. The price increase at any shorter length is at least
$$
                            j(d-U/K)-1/K>0 .
$$
Indeed $B\ge2$ since $(K-r)B\ge a>K$, so $U\le K-2$. This proves (3).

If both tests fail, then
$$
            a\le(K-r)(K-U),\qquad a+Kd\le rU,\qquad a\equiv rU\bmod K .
                                                                         \tag{4}
$$
Consequently $a^2<r(K-r)U(K-U)\le K^4/16$ and $d<K$. This proves the unbounded parameter assertions.

## 4. Finite check for $K\le18$ and all target sizes

Run `python -B -S -O experiments/progression_completion.py`. The [script](../experiments/progression_completion.py) first checks the exact prices and strict margins of 32,708 first-anchor and 38,076 last-anchor cases. It then enumerates the tuples $(K,a,d,R)$ left by (4). Use $1\le r<K$, $\gcd(r,K)=1$, $1\le U\le K$. Starting at $rU-K$ decrease $a$ by $K$ while $a>K+r$, imposing the first inequality of (4). Take every $1\le d\le(rU-a)/K$ coprime to $a$ and $R=K+r,2K+r,\ldots<a$. This covers every remaining possibility.

The length $L$ is still unbounded. To resolve it, enumerate floor vectors at the left limits of the breakpoints $j/w_i$, where $w_i=a+di$ and $1\le j\le w_i$. This includes fractions not in lowest terms. Subtract the cost of using the first weight by forming
$$
                          P_i=a h_i-w_i h_0 .
$$
Minimizing $\sum n_iP_i$ is equivalent to (1). For the infinite range of lengths use only directions with $P_i>0$ for $i>0$.

At such a direction no optimum can have $a$ or more positive offsets. Indeed among any $a$ such offsets a nonempty consecutive sublist has sum divisible by $a$, by comparing partial sums modulo $a$. Its **weight** is then a multiple of $a$, so replacing it by that many units of weight $a$ strictly lowers the adjusted price. Thus it suffices to optimize over sums of positive offsets $y\le K(a-1)$ congruent to $R$ modulo $a$.

For each such $y$, dynamic programming over offsets $1,\ldots,K$ gives the minimum adjusted price, number of minimizing partitions and a minimizing length. If a single partition wins over all eligible $y$, let $l$ be its length. It extends uniquely by zero offsets to every target $aL+dR$ with
$$
                           L\ge l+d(y-R)/a .
$$
The zero count is exactly the excess in this inequality. For each tuple the program finds such a direction, and it uses direct dynamic programming over the original weights at any lengths from $\lceil R/K\rceil$ below the resulting threshold. The recurrence in both searches adds the current part to a previously computed smaller total, processing parts in increasing order and adding counts on ties.

| $K$ | Tuples from (4) | Individual shorter lengths checked |
|---|---:|---:|
| 2 through 8 | 0 | 0 |
| 9 | 2 | 0 |
| 10 | 2 | 0 |
| 11 | 12 | 0 |
| 12 | 11 | 0 |
| 13 | 43 | 6 |
| 14 | 24 | 1 |
| 15 | 46 | 2 |
| 16 | 89 | 12 |
| 17 | 222 | 21 |
| 18 | 127 | 0 |

This is a finite Python verification of the exceptional parameters, with the reduction to finitely many lengths proved above. It does not establish (1) in all progressions with $K>18$.
