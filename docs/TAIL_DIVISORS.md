# A lower bound for the bottom width from consecutive integers in the tail

**The arithmetic lemma in Sections 1–3 is unconditional.** It gives a restriction on polynomial identities between signed factorial sums. Sections 4–5 combine it with the paper deductions from the [external height input](HEIGHT_REPLAY.md). In particular the remaining interval in [the three-group analysis](THREE_PREFIX.md) is excluded when the bottom width is small enough.

## 1. A polynomial identity with excess weight

Use signed sums $B_i$ of distinct positive-index factorials in successive nonempty groups $0\le i\le k$ with least indices $a_i$, followed by an arbitrary nonempty signed tail $C$ with least index $A$. Write $N\to\infty$ for the largest index. Assume
$$
        a_i/N\to\nu_i,\quad A/N\to v,\qquad
        0=\nu_0<\nu_1<\cdots<\nu_k<v\le1 .
$$
Suppose a **fixed** nonzero polynomial $S\in\mathbb Q[X_1,\ldots,X_k]$ satisfies
$$
                     C=B_0 S(B_1/B_0,\ldots,B_k/B_0)
$$
and every monomial in it has weight $n\cdot\nu>v$. In particular $|n|=\sum_i n_i\ge2$ on its support. Define
$$
       \gamma=\min_{n\in\operatorname{supp}S}
              \frac{n\cdot\nu-v}{|n|-1}>0,\qquad
       U=\frac{\log N}{\log\log N},\qquad D_0=B_0/a_0! .
$$
Then, for the bottom width $d_0=\max_{i!\text{ in }B_0}i-a_0$,
$$
       \boxed{\displaystyle
        \liminf\frac{d_0}{U^2}\ \ge\
        \liminf\frac{\log|D_0|}{U^2\log N}\ \ge\ \frac{\gamma}{2v}.}     \tag{1}
$$
The assumption on the least indices suffices. There is no restriction here on the number or widths of the other groups. The first inequality follows from $|D_0|\le2N^{d_0}$.

## 2. The tail misses many divisors

Put $D=C/A!$ and let $\epsilon_j$ be its signed digits at offsets $j\ge0$, with zeros at absent indices and beyond the last index. Thus $|\epsilon_0|=1$. For every integer $h\ge3$,
$$
       D\equiv E_h=\sum_{j=0}^{h-1}\epsilon_j(-1)^j
                      \frac{(h-1)!}{(h-1-j)!}\pmod{A+h}.
$$
Indeed all later products contain $A+h$ and we can replace $A+i$ by $i-h$ in every earlier one. Moreover
$$
                  0<|E_h|\le 3(h-1)! .
$$
The upper bound is the exponential series estimate. Nonvanishing follows by reduction modulo $h-1\ge2$, leaving exactly $\epsilon_0$. The restriction $h\ge3$ is useful since cancellation at $h=2$ is possible.

Fix $0<\lambda<1$, and put $H=\lfloor\lambda U\rfloor$. For all $3\le h\le H$, $3(h-1)!\le N^{\lambda+o(1)}<A+h$ eventually. Thus **every one** of the $H-2$ consecutive integers $A+3,\ldots,A+H$ fails to divide $D$.

## 3. Charging the missing prime factors to the bottom group

On a subsequence attaining a finite liminf for the middle expression in (1), $\log |D_0|=O(U^2\log N)$. For any monomial $c_n X^n$ of $S$ its contribution to $D$ has order at $p$ at least
$$
 \operatorname{ord}_p(c_n)+\sum_i n_i\operatorname{ord}_p(a_i!)
           -\operatorname{ord}_p(A!)
           -(|n|-1)(\operatorname{ord}_p(a_0!)+\operatorname{ord}_p(D_0)).
                                                                         \tag{2}
$$
Take any fixed $0<\gamma'<\gamma$. Eventually
$$
              \sum_i n_i a_i-A-(|n|-1)a_0
                        \ge (|n|-1)\gamma' N
$$
simultaneously for all terms. Legendre's formula approximates each factorial order by its index divided by $p-1$ with error $O(1+\log N/\log p)$. Thus at $p\le\sqrt{2N}$, (2) is at least $\gamma' N/(p-1)-O(U^2\log N)$ uniformly. This exceeds the order in any $A+h$ under consideration. The whole sum has at least this lower bound as well.

Each $A+h$ therefore has a prime $p_h>\sqrt{2N}$ missing from $D$. It has order one in $A+h\le2N$. The primes $p_h$ are distinct since the interval length is less than $\sqrt{2N}$. At $p_h$ all factorial orders are single floors and all coefficients are units. Some term must have order at most zero, so (2) yields
$$
                 \operatorname{ord}_{p_h}(D_0)\ge
                             \gamma' N/p_h-O(1).
$$
This also shows $N/p_h=O(U^2)$ uniformly by the bound on $\log|D_0|$. Thus $\log p_h=(1+o(1))\log N$ uniformly.

Write $l_h=(A+h)/p_h$, and put $M=H-2$. For each $1\le d\le M$, every multiple of $d$ in our interval has $d\mid l_h$, since $p_h>M$. Write $\varphi$ for Euler's totient. Summing the identity $\sum_{d\mid l}\varphi(d)=l$ gives
$$
   \sum_{h=3}^H l_h\ \ge\
       \sum_{d=1}^M\varphi(d)\lfloor M/d\rfloor
        =\sum_{j=1}^M j=\frac{M(M+1)}2.                                \tag{3}
$$
This identity counts the integers from 1 through $l$ according to their gcd with $l$. The floor bound uses only consecutiveness of the $M$ integers.

Since $N/p_h=(1/v+o(1))l_h$ uniformly, summing the distinct prime contributions yields
$$
          \log|D_0|\ge
           \left(\frac{\gamma'\lambda^2}{2v}-o(1)\right)U^2\log N.
$$
Let $\lambda\uparrow1$ and $\gamma'\uparrow\gamma$ to prove (1).

## 4. Exclusion for three thin initial groups

Retain the [thin group hypotheses](THIN_PREFIX.md) with $k=2$, hence $m=o(N)$ and all three initial widths $o(N/\log N)$. In the power case allow any fixed $q\ge2$. In the mixed powerful case take $q=2$ and impose the rational independence there. The positions satisfy
$$
                     0<\nu_1<\nu_2\le1/q<v .
$$
We claim in both cases
$$
                \boxed{\displaystyle\liminf d_0/U^2\ge 1/18 .}          \tag{4}
$$
In particular if the bottom group is a fixed sum, or even a moving group of width $o(U^2)$, these conditions exclude an unbounded sequence. The number and distribution of terms above the cut remain unrestricted.

Use [the three-interval result](THREE_PREFIX.md). In its main band, write $a=\nu_1=1/(2q)$ and $y=\nu_2$, so $y\le3a/2$ and $2a<v\le3y/2$. Then
$$
 S=\left(1+\frac{X+Y}{q}-\frac{q-1}{2q^2}X^2\right)^q-1-X-Y .
$$
The quadratic part consists only of $XY,Y^2$. Its least weight $a+y$ exceeds $v$. For degree $d\ge3$,
$$
          \frac{da-v}{d-1}\ge\frac{3a-v}{2}\ge a+y-v ,
$$
since $v>a$ and $a+v\ge2y$. Thus $\gamma=a+y-v\ge a/4$ while $v\le9a/4$. Formula (1) gives (4).

In the other band, possible only for $q>2$, the polynomial is
$$
                    S=(1+(X+Y)/q)^q-1-X-Y .
$$
Here $v\le3\nu_1/2$, so $\gamma=2\nu_1-v\ge v/3$ gives even $1/6$ in (4). For **two** initial groups ($k=1$) the [curve result](TWO_PREFIX_CURVE.md#perfect-powers-with-a-lower-cut) leaves only the analogous linear truncation for higher powers under the thin width assumptions. The same $1/6$ bound follows by setting $Y=0$.

## 5. Arbitrarily many rationally independent initial positions

Keep the thin group hypotheses with any fixed $k\ge1$ and assume $\nu_1,\ldots,\nu_k$ rationally independent. The mixed powerful case uses $q=2$ as before. Then
$$
                         \liminf d_0/U^2>0 .                           \tag{5}
$$
No uniform constant in the positions is asserted here.

Suppose instead $d_0/U^2\to0$ after extraction. The [ordinary polynomial construction](THIN_PREFIX.md#2-removing-the-extra-lattice-in-case-2) for powerful numbers or [the root formula](PREFIX_POWERS.md) for powers gives $C/B_0=S(x)$ for a fixed polynomial after a further extraction. Its least weight $s$ is at least $v$. In the power case this follows also from (2) of the root formula, since rational independence prevents ties and the first omitted weight must be at least $v$. The constant and linear terms vanish. If $s>v$ then (1) is a contradiction.

Suppose $s=v$. There is a unique least monomial $X^n$ and $\sum n_i\ge2$. Choose a sufficiently large fixed real $u$ with
$$
        \sum_i n_i\lfloor u\nu_i\rfloor
                               <\lfloor uv\rfloor                     \tag{6}
$$
and avoiding integral values of $u\nu_i$ and $uv$. To see existence, take $u$ just below arbitrarily large multiples of $1/\nu_i$ for an $i$ with $n_i>0$. Its fractional part $\{u\nu_i\}$ is close to one. If $n_i=1$, another participating fractional part has a strictly positive left limit at that multiple (equal to one when its argument is integral). This makes the sum of the participating fractional parts with multiplicities exceed one. The finitely many other monomials have strictly larger weights, so for all sufficiently large $u$ their floor sums are strictly larger too.

Take clean primes with $N/p$ in a small fixed interval around this $u$, as in the [thin group proof](THIN_PREFIX.md#1-what-the-prime-intervals-see). They have the same floor values for all large $N$. The unique least monomial gives the exact order of $S(x)$ on the left of (6), whereas the tail requires at least the right side. This proves (5).

The same reasoning applies to the power case whenever the smallest weight strictly above $1/q$ in the monoid generated by the initial positive positions has a unique representation and is at least $v$. Indeed the corresponding coefficient in $S$ is $-q$ times its nonzero coefficient in the omitted series. The [floor separation argument](FLOOR_SEPARATION.md) handles additional cases with ties.

## 6. Verification scope

[Cofactor.lean](../spectral/Cofactor.lean) proves the missing-divisor implication after normalization by the first sign, with the strict residue size bound as hypothesis. It also proves (3) in the form that any positive cofactors preserving divisibility by every $d\le M$ have sum at least $1+\cdots+M$. The size estimate for $E_h$, the valuations, the asymptotic constants and the geometric applications are paper arguments.

Run `python -B -S -O experiments/tail_divisor_controls.py` for 88,560 signed residue tests, 16,000 cofactor intervals including 655 equality cases and 11,760 rational comparisons for the width constant. The tests include the failure at $h=2$ and exact attainment of $1/18$ in the parameter inequalities.
