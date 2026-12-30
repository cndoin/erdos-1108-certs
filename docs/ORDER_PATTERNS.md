# Local restrictions on prime orders, with errors allowed

**Unconditional paper proof for review.** The
[per-word sieve](WORD_SIEVE.md) works in progressions of minima
starting arbitrarily far out. It also detects many simultaneous
failures of a prescribed order pattern. Finite steps are in
[OffsetLock.lean](../spectral/OffsetLock.lean) and
[OrderPatterns.lean](../spectral/OrderPatterns.lean).

## 1. A local statement

Use $L=\log Y$, $B=4e^{100}$ and
$H=\lfloor 10^{-5}\sqrt{L/(B\log L)}\rfloor$ as in the per-word sieve.
For $Y$ sufficiently large consider $Y$ positive minima
$$
             m=a+dj,\quad 0\le j<Y,\quad
             a\ge1,\qquad 1\le d\le\exp(\sqrt{L\log L}).
$$
There is **no upper bound on $a$**. For each prime $L^4<p\le L^B$
prescribe an integer $q_p\ge2$ and an arbitrary function
$f_p:\mathbb Z/p\mathbb Z\to\mathbb Z/q_p\mathbb Z$.
For all but $O(Y3^{-H})$ of the minima the following holds:

For **every** finite signed sum $F$ of distinct factorials with this
minimum, there are more than $H$ primes in the band satisfying
$$
                 v_p(|F|)\not\equiv f_p(m\bmod p)\pmod{q_p}.            \tag{1}
$$
They can be taken with $p\mid m+h$ at some $3\le h\le H$ and
$v_p(|F|)=v_p(m!)$. The constant in the exceptional count is absolute.
The prescription is fixed before counting the minima.

For instance, with any fixed $q\ge2$ and $b\ge1$ choose
$q_p=q$ and $f_p=v_p(b)\bmod q$. The bound applies to all
$|F|=b z^q$ and still holds if the prime orders are allowed to
deviate from that pattern at up to $H$ primes. With $q=2$, it
bounds the number of minima admitting a sum in any one prescribed
rational square class. In particular for each exponent separately
the possible minima have upper Banach density zero, uniformly in
the exponent. The estimate holds even for any list of at most $2^H$
prescriptions at the cost of replacing $3^{-H}$ by $(2/3)^H$.

## 2. Changes to the sieve

Fix the first $H$ digits including the minimum. Use only the
first band of [Section 2](WORD_SIEVE.md#2-first-choose-the-word),
deleting also every prime dividing $d$. The extra reciprocal loss
is at most $L^{-4}\log d/\log 2=o(1)$. At each retained hit the
order of $|F|$ agrees with that of $m!$ by reduction at the negative
offset. The positive normalized case is `locked_valuation`.
The signed case follows since changing sign preserves nondivisibility
and orders. Each of the $H-2$ hit offsets specifies a unique class
of $j\bmod p$, because $p\nmid d$. The factorial moment expansion
and the lower-tail bound are unchanged, in particular fewer than
$75H$ hits cost probability $O(12^{-H})$.

With $k=10H$ prescribed hits and $P$ the product of their primes,
a progression for $j$ now gives successive minima $m_0+dPi$ with
$Y/P+O(1)$ terms. At a base $p\mid P$, the quotient entering the
digit argument is
$$
            \lfloor m_0/p\rfloor+(dP/p)i .
$$
The slope is prime to $p$. The starting quotient may be arbitrarily
large, since only its low residues and cancellation of the high
digits in a difference are used. In [the carry estimate](DIGIT_CORRELATIONS.md#3-conditioning-differencing-and-independent-residues)
replace $P/p$ by $dP/p$. The scale estimates in
[Section 4](WORD_SIEVE.md#4-cancellation-on-the-first-band) still
give $\log(dPR/M_i)\le -L/(10k)$: explicitly
$$
            \log d + kB\log L+B\log L\le L/(40k)
$$
for large $Y$, by $k=10H$ and the definition of $H$. Neither the
joint period nor the number of terms changes. Thus the same
$e^{-20H}$ cancellation holds.

On each of these progressions the targets $f_p$ are constants.
Use a separate frequency $\theta_p=\lfloor q_p/2\rfloor/q_p$
at each prime and translate the weight by its target. The
coefficients can now be complex, with absolute values still
$1/2,1/4,1/4$, and all nonconstant frequencies still have distance
at least $1/3$ from the integers. Hence the factorial moment of
the number of matching hits obeys the same upper bound as before.

If at most $H$ of the hits fail to match and there are at least
$75H$ hits, then at least $74H$ match. Use the lower bound
$(64H)^k/k!$ for the binomial coefficient in the moment argument.
This gives probability at most
$$
       (101/128)^{10H}+e^{-20H}(101/64)^{10H}+O(e^{-L/3})
$$
outside the lower-tail exception. Each displayed main term multiplied
by $3^H$ is at most $3^{-H}$, as
$9\cdot101^{10}<128^{10}$ and $9\cdot101^{10}<2^{20}64^{10}$.
Union over the ternary words proves Section 1.

## 3. Consequence for products

Assign to each minimum in the progression an arbitrary signed
factorial sum with that minimum. There exist $H$ distinct minima
whose assigned values have the following property: **every nonempty
subset product** has odd order at more than $H$ primes in the band.
In particular the absolute values give independent classes modulo
rational squares.

Choose successively, using the parity vectors of all previous subset
products, including 1, as constant target patterns. While fewer than
$H$ values have been chosen, the total exceptional count is
$O(Y(2/3)^H)=o(Y)$, so a fresh minimum remains. A mismatch with
a previous product means odd order in the extended product.
These are the finite steps `pattern_escape` and `pattern_product`.
The selection can depend on the assignment of sums.

## 4. All exponents simultaneously on the original scale

In $X\le m<2X$, take $Y=X$, $d=1$. Outside $O(Xe^{-cH})$ minima,
for **every** signed word of minimum $m$ and **every** $q\ge2$,
there are more than $H$ primes in the union of the two bands
of the per-word sieve whose orders in $|F|$ are not divisible by $q$.

Indeed require more than $H$ hits in the higher band.
Fewer or exactly $H$ cost $O((4/3)^H e^{-19H/4})$ per word by
the same independent-model comparison. At most $H$ failures across
both bands then leave a successful hit in each band, outside the
first-band lower-tail exception. As in
[Section 3](WORD_SIEVE.md#3-few-hits), their digit sums bound $q$
by a fixed power of $L$. The union of Section 1 with zero targets
over these exponents costs only $\exp(o(H))$ as a factor. This
use of the size of $m$ is why the unrestricted starting point in
Section 1 is stated for prescribed patterns.

Thus the least positive integer $b$ such that $|F|=b z^q$ for
an integer $z$ satisfies
$$
          \log b \ \ge\ 4H\log L \ \gg\ \sqrt{\log X\log\log X}.
$$
In particular the squarefree part of any powerful sum with such a
minimum has this lower bound on its logarithm. The estimate leaves
powerful sums with large squarefree parts open.

[Finite checks](../experiments/order_patterns.py) test 1,782 quotient
shifts, the numerical inequalities, 590 product comparisons and all
255 nonempty products in a sample selection of eight words.
