# Four terms and the extremal least index 14

Let $S$ be a nonempty finite set of positive integers, $m=\min S$ and
$F=\sum_{s\in S}s!$. The upper end of $S$ is unrestricted.

**Theorem.** If $m\ge18$ and $|S\cap[m,2m)|\le4$, some prime
$m/2<p\le m$ divides $F$ exactly once. This remains true with an
arbitrary multiple of $(2m)!$ in place of the tail.

Consequently the following statements hold without an upper cutoff on $m$.

* With **at most four terms**, a powerful $F$ has minimum in
  $\{1,2,4,6,10,14\}$. If $m>10$ it must have **exactly** the form
  $14!+17!+24!+d!$ with $26\le d\le565$. The
  [minimum-14 certificates](README-min14.md) reduce this further to
  the 16 unresolved values of $d$ listed there. In particular 143
  remains open. No attainment is claimed for minima 6, 10 or 14.
* With **at most four terms**, the possible minima of perfect powers
  of exponent at least two are exactly **1, 2, 4**. Examples are
  $1!+2!+3!=3^2$, $2!+3!=2^3$ and $4!+5!=12^2$.
  In fact, a perfect power of any other minimum requires at least
  five terms in $[m,2m)$, however many later terms are allowed.

The argument is unconditional and computer-assisted. It does not prove
finiteness even for four terms at the smaller minima. It is a research
proof for review, with no Lean formalization.

## 1. Four intervals of primes

This is an explicit specialization of the least-block method of
[Brindza and Erdős](https://doi.org/10.1017/S1446788700033255)
and the prime-weight recurrence in [Pineda Montoya, Section 3](https://hexagonmath.org/pdf/2612.02765v1).
We use a prime-gap bound at the first step, followed by Chebyshev bounds.
For the finite range we instead use the actual prime ranks and exact
residues in the remaining intervals.

Suppose $m\ge2$ and there are at most four terms in the window.
List their indices as $n_1=m<n_2<\cdots$, padding missing positions
with $2m$. Also put $n_5=2m$, $h_j=n_j-m$. Thus $h_1=0$ and $h_5=m$.
Suppose every prime in $(m/2,m]$ fails to have order one.
For each nonempty interval $(n_j/2,n_{j+1}/2]$, $1\le j\le4$, every
prime $p$ in it must divide the positive integer

$$
D_j=\sum_{i\le j} n_i!/m!.
$$

Indeed $v_p(m!)=1$ and all terms from $n_{j+1}$ onward vanish
modulo $p^2$. No later choice affects this test. We have $D_1=1$
and $D_j\le 2(2m)^{h_j}$ by summing the decreasing factorial ratios.
This last bound is needed only on nonempty intervals.

Write $\vartheta(x)=\sum_{p\le x}\log p$ and $A=1+2\log(2m)$.
If $\vartheta(v)-\vartheta(u)\ge v-u-E$ throughout $m/2\le u\le v\le m$,
the bound on $\log D_j$ implies

$$
h_{j+1}\le A h_j+2\log 2+2E.
$$

This inequality holds trivially for an empty interval as well.

### From a billion through $10^{14}$

The [prime gap computation of Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/gaps.html)
(Math. Comp. 83, 2014, Table 8) gives consecutive gaps at most 1476
through $4\cdot10^{18}$. Here the next prime $p$ strictly above $m/2$
is at most $m$, and $p-m/2\le1476$. Since $D_1=1$ we need $n_2<2p$.
Hence $h_2<3000$.

By [Büthe, Theorem 2, (1.6) and (1.7)](https://arxiv.org/pdf/1511.02032),
$x-1.95\sqrt{x}\le\vartheta(x)<x$ for $1423\le x\le10^{19}$.
Thus $E=2\sqrt m$ suffices. Three steps would give

$$
1=h_5/m\le 3000 A^3/m+5(A^2+A+1)/\sqrt m < 0.61.
$$

Indeed each summand decreases for $m\ge10^9$, by differentiating
with $mA'=2$. At $10^9$ use $41<A<45$ and $\sqrt m>31000$.

### From $10^{14}$ onward

Set $L=\log(m/2)>30$. By [Broadbent, Kadiri, Lumley, Ng and Wilk,
Theorem 1, discussion of Table 4 and Table 15](https://arxiv.org/pdf/2002.11068),
$|\vartheta(x)-x|\le0.0244x/\log^3 x$ for $x\ge e^{30}$.
We may use $E=0.0488m/L^3$. Therefore
$2\log 2+2E\le0.1m/L^3$, since $L^3/m$ decreases in this range.
Also $A=1+2(L+\log4)<2.13L$. Now the **four** steps starting at zero give

$$
1=h_5/m\le \frac{1}{10}\sum_{j=0}^3\frac{2.13^j}{30^{3-j}}
=\frac{265065229}{270000000}<1.
$$

The numerical margins and logarithms used here are checked by
[rational arithmetic](minimum_four.py). The published prime estimates
are external mathematical inputs.

## 2. Covering every smaller minimum

Let $p_i,p_{i+1}$ be consecutive primes. All $m$ in the block
$[a,2p_{i+1})$ with $a=2p_i$ have the same first test prime $p_{i+1}$.
For $a\ge2048$ and any nonempty interval of Section 1, the number of
its primes is bounded by

$$
\left\lfloor 6h_j/5\right\rfloor+1.
$$

Indeed the product divides $D_j$, each prime exceeds $m/2$ and
$2m\le(m/2)^{6/5}$ since $m/2\ge4^5$. The first interval has zero primes.

Start at the rank $r=i+1$. For $j=2,3,4$, in order, set

$$
H_j=2p_r-1-a,\qquad r\gets r+\lfloor6H_j/5\rfloor+1.
$$

Reject the entire block if the **final** $p_r\le a$. To see why,
in this case each intermediate $p_r$ is also at most $m$. Before
step $j$, at most $r-i-1$ primes have been covered by the preceding
intervals. Hence $n_j<2p_r$ and $h_j\le H_j$. After the last step
there are still at most $r-i-1$ primes covered, yet $p_r$ itself
is among the $r-i$ primes that must be covered. This is impossible.

### Exact checks where the rank bound is insufficient

In the [first program](minimum_four.cpp) apply the block argument from
11 through $10^9$, going directly to residue tests when $a<2048$.
The [counts](minimum_four.csv) group whole blocks by the band containing
their first tested integer, so band lengths can vary around $10^8$.
There are 26355865 blocks. Exactly 2014859 minima need direct tests,
the last at 16842805.

In a direct block put $p=p_{i+1}$ and $b=\max(11,2p_i)$.
For the indices from $b$ through $2p-1$, the weights $s!/b!\bmod p$
are units. For each possible minimum in this block, **all** selected
indices below $2p$ must give a zero sum modulo $p$ in these weights.
There cannot be just one term there. Loop over the last two selected
indices and match their negative sum against all earlier singletons,
pairs and the empty choice. Retain collisions. The first test gives
41527 pairs, 4363 triples and 78600 quadruples.

For each match, the next term must have index at least $2p$.
Take the first remaining prime $q\le m$ with a nonzero current
sum modulo $q$ after division by $m!$. The next selected index must
lie below $2q$. Try all allowed next indices and repeat, retesting
earlier primes after each addition. A prefix passes if all tests
already vanish. This records a necessary prefix, without requiring
the rest of the window to be empty. The seven passing prefixes are
precisely the rows with $m\ge11$ in Section 3. In particular **none
has minimum at least 18**.

The [second full check](minimum_four_check.cpp) covers $18\le m\le10^9$.
It uses a segmented prime sieve. It applies the rank test only to
blocks starting at or beyond 20000000, now with
$\lceil8H_j/7\rceil+1$ since $m/2\ge4^7$. For all other blocks it
normalizes the first window by the weight of $(2p-1)!$ after division
by $m!$. The coefficient at $2p-1-t$ is then $(-1)^t/t!$ modulo $p$.
It indexes the last one or two positions and iterates over the first
two. At each subsequent prime it tries the entire next strip of
indices, retaining all zero sums even if the preceding sum was already
zero. Reaching a prime above $m$ would signal a surviving word and
abort. This run directly tests 20000020 minima. Its first windows
give 664877 pairs, 6357 triples and 118186 quadruples. None survives.

## 3. From the window to actual sums

For each $2\le m\le17$ let $p_*$ be the largest prime at most $m$.
Enumerate all subsets of $[m,2p_*)$ of size at most four containing
$m$ and retain those whose sum is divisible by $p^2$ for every
$m/2<p\le m$ prime. The [Python check](minimum_four.py) finds
exactly the following. In the last column the prime divides the
displayed prefix sum exactly once.

| Minimum | Indices below $2p_*$ | Prime of order one |
| ---: | --- | ---: |
| 2 | 2, 3 | |
| 4 | 4, 5 | |
| 6 | 6, 9 | 101 |
| 8 | 8, 9, 11, 12 | 23 |
| 10 | 10, 12 | 19 |
| 12 | 12, 13, 14, 15 | 19 |
| 12 | 12, 13, 14, 18 | 43397 |
| 14 | 14, 17, 24 | 283 |
| 14 | 14, 19, 23, 24 | 79 |
| 15 | 15, 16, 21, 22 | 17 |
| 16 | 16, 20, 22 | 23 |
| 17 | 17, 19, 20, 24 | 42209 |

For at most four terms in total, each full row with four entries
and a witness is excluded. A shorter prefix with a witness $q$ must
be extended below $2q$. At minimum 16 the only possible fourth
indices are 26 through 45. The prime 23 still works for each except
28, where the prime 47 works. At 14 we recover the claimed interval
and the earlier [direct checks](min14.py). At 6 the third index
must lie in $[10,201]$ and at 10 in $[14,37]$.

For the perfect-power assertion at these small minima the script
uses the [prefix test](minimum_windows.md) separately for 3 and
5 through 17. It closes every branch within six positions, using
only orders and unit residues fixed for all continuations.
For $m\ge18$ any perfect power is powerful and Section 1 or 2 applies.

## Replay from experiments

Use a 64-bit C++17 environment and Python 3.11+. Keep stderr separate.

~~~sh
set -eu
g++ -O3 -std=c++17 minimum_four.cpp -o four
g++ -O3 -std=c++17 minimum_four_check.cpp -o second
./four > counts.csv 2> leaves.txt
./second > second.csv
python3 -S -O minimum_four.py counts.csv leaves.txt second.csv
~~~

Running the Python file alone checks the archive, finite small cases
and constants. Reproducing the two range computations requires the
executables. For the subsequent reduction to 16 values use the
separate replay in [README-min14.md](README-min14.md).
