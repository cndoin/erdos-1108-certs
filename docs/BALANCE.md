# Two powerful parts in a sum of high prime orders

**Paper proof for review using the [rational abc input](MULTIPLE_GAPS.md#2-the-higher-abc-input).**
This improves the 24-full threshold in [the previous cut argument](CUT_THRESHOLD.md).
The [Lean file](../spectral/Balance.lean) verifies the two local inequalities
and the two exact sums of weights. The use of abc and the prime number
theorem is on paper.

## 1. Finiteness within a restricted family

Let $F$ be any positive sum of distinct positive-index factorials of
maximum $N$. Split at any two consecutive selected indices into a
nonempty lower sum $A$ and a nonempty upper sum $B$ starting at $n!$.

Only finitely many such sums have **both parts powerful** at some
cut and satisfy either of the following conditions:

* Every prime order in $F$ is zero or at least 13.
* $F$ is a twelfth power.

This includes all perfect powers of exponent at least 12. There is
no restriction on the number of factorials in either part. It still
leaves sums with no cut into two powerful parts, including potential
high powers.

In fact put
$$
 M=n!,\quad d=\gcd(A,B),\quad g=\gcd(F,M),\quad
 V=\log(F/g),\qquad G=\log(MF/(AB)).
$$
Here $G>0$ since $A<M$. Let $P$ be the product of primes $p>n$
not dividing $F$ that occur once in $AB$, and $J$ the product of
primes with $v_p(M)=v_p(B)=1$, including primes of $F$ if present.
For every cut, under either condition on $F$ and for large enough $N$,
$$
              \log P+2\log J\ge G+n/2000+V/20000.                       \tag{1}
$$
Thus it suffices that $P=J=1$ to exclude large solutions.
In the earlier 48-full result there is no $J$ term, a different
conclusion that applies even to the last cut with $B=N!$.

## 2. Count the radical only after reducing the triple

Let $U=\operatorname{lcm}(A,B,F)=ABF/d^2$ and
$\mathcal R=\operatorname{rad}((A/d)(B/d)(F/d))$.
Indeed the three integers after dividing by $d$ are pairwise coprime.
For any prime $p$ write
$$
        j=v_p(M),\quad b=v_p(B),\quad e=v_p(F),\quad u=v_p(U),
        \qquad \chi={\bf1}_{p\mid\mathcal R} .
$$
We have $j\le b\le u$ and $e\le u$. Moreover $\chi=0$ precisely
when $b=e=u$: then $A=F-B$ has order at least $u$, so all three
orders are equal. In particular this prime costs nothing in the
primitive radical.

For each $\epsilon>0$, abc gives
$$
  G+\log(U/M)=2\log(F/d)
                 \le2\log\mathcal R+\epsilon V+O_\epsilon(1)             \tag{2}
$$
since $g\mid d$. We estimate the difference between the two sides
prime by prime, retaining the size of the upper block.

## 3. Two choices of weights

Use $t=10/13$ in the 13-full case and $t=3/4$ in the twelfth-power
case. Both functions $f$ below have $f(0)=0$.

* For 13-full totals use $13 f(1)=33$ and
  $13 f(j)=\min(10j,3\max(1,13-j))$ for $j\ge2$.
* For twelfth powers use $4 f(1)=10$. For $2\le j<36$ put
  $r=j\bmod 12$. Use $4 f(j)=4$ when $r=0$ and
  $4 f(j)=\min(3r,12-r)$ otherwise. Use zero for $j\ge36$.

The local inequality is
$$
 u-j+t(b-e)-2\chi+{\bf1}_{p\mid P}+2{\bf1}_{p\mid J}
                  \ \ge\ f(j)-2{\bf1}_{j>0}.                            \tag{3}
$$
These are `full_balance` and `power_balance`. The equivalence
$p\mid P$ iff $j=0,u=1,e=0$ uses $F=A+B$: when $p\nmid F$ at
most one of $A,B$ is divisible by $p$.

For the weighting, observe
$$
         u-j+t(b-e)=(1-t)(u-j)+t(b-j)+t(u-e).
$$
For $j=1$, the upper block either supplies $b\ge2$ or is charged
in $J$. For $j>0$ and $e<j$, the cost is at least $t(j-e)$,
and for $e>j$ it is at least $(1-t)(e-j)$. At $e=j=b$ a prime
either disappears from the radical or has $u>j$. This gives
a positive weight even at $j\ge13$ for 13-full totals. For
twelfth powers, compare $j$ with the two surrounding multiples
of 12. If $e=j$ then either $u>j$ gives at least one unit from
$u-j+t(b-j)$ or $\chi=0$ returns two units. For $j=0$ a positive
$e$ pays at least $(1-t)e\ge2$, and $e=0$ leaves at most the
order-one exception in $P$.

## 4. Summation and strict slack

Multiply (3) by $\log p$ and sum. Combining with (2) yields
$$
 \log P+2\log J\ge G+t\log(F/B)
       +\sum_{p\le n}f(v_p(M))\log p
       -2\vartheta(n)-\epsilon V-O_\epsilon(1).                          \tag{4}
$$
The prime sum is $(\kappa+o(1))n$. For fixed $j$ and sufficiently
large $n$, the primes of order $j$ in $M$ lie exactly in
$(n/(j+1),n/j]$. In the first case all primes through $n/13$
have weight $3/13$. The prime number theorem thus gives

| Case | Exact $\kappa$ | Lower bound |
|---|---|---|
| 13-full | $\sum_{j=1}^{12} f(j)/(j(j+1))+3/169=80153/40040$ | $2.001$ |
| Twelfth power | $\sum_{j=1}^{35} f(j)/(j(j+1))=11688153958739/5834486985600$ | $2.003$ |

The identities after clearing denominators and the strict
lower bounds are `full_coefficient` and `power_coefficient`.

To deal with $V$ much larger than $n$, the
[every-cut bound](CUT_BUDGET.md#1-general-form) gives
$$
 \log P+2\log J\ge G+(5/6)V-2\vartheta(n)-\epsilon V-O_\epsilon(1)
$$
since either total is 12-full. Use weight $1/10000$ on this
last inequality and $9999/10000$ on (4). Set $\epsilon=1/40000$
and drop the positive term in $\log(F/B)$. The limiting coefficient
of $n$ exceeds $1/2000$ and that of $V$ exceeds $1/20000$.
The first margin absorbs the $o(n)$ and constant terms for large $n$.
For bounded $n$ the second margin suffices as
$V\ge\log(N!/n!)\to\infty$. This proves (1) uniformly.

[Finite checks](../experiments/balance.py) test the lcm and primitive
support on 200,000 prime instances and independently minimize local
costs over finite ranges to recover the rational coefficients.
The unbounded local inequalities are checked by Lean.
