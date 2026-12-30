# The least multiplier and the range of a factorial progression

**Paper proof for review using the [external truncated height inequality](HEIGHT_REPLAY.md).**
[NextOrder.lean](../spectral/NextOrder.lean) proves four local statements.
This extends [the powerful prefix estimate](POWERFUL_PREFIXES.md).

## 1. Two types of prime orders

Fix an integer $q\ge2$. An admissible integer is positive. Choose one
of the following rules and apply it to every prime. The function $f(j)$
is the least nonnegative addition to order $j$ making it admissible.

| Rule | $f(j)$ | $\kappa$ |
|---|---|---|
| $q$-full, all positive orders at least $q$ | $f(0)=0$, $f(j)=(q-j)_+$ for $j>0$ | $q-\sum_{j=1}^q1/j$ |
| Exact $q$-th power, all orders divisible by $q$ | $(-j)\bmod q$ in $[0,q-1]$ | $\sum_{j\ge1} f(j)/(j(j+1))$ |

Define
$$
 L(a)=\prod_{p\mid a}p^{f(v_p(a))}.
$$
This is the least positive integer such that $aL(a)$ is admissible,
since any multiplier completing $a$ must include these orders.

**Progressions.** For any fixed $0<c<\kappa$, every residue class
modulo $n!$ contains at most $O_{q,c}(1)$ positive integers $A$ with
$$
                         A L(A)\le n!\exp(cn).                           \tag{1}
$$
In particular the count of admissible $A$ up to this limit is bounded.
For $c>\kappa$ that count is unbounded already in the zero class.
We make no assertion at the endpoint $c=\kappa$.

**Factorial words.** Fix all digits below $n!$ and allow arbitrary
binary digits from $n!$ through $(n+\lfloor cn/\log n\rfloor)!$.
For $c<\kappa$ positive there are only $O_{q,c}(1)$ choices giving
an admissible sum. The $q$-full bound includes the union of all
perfect powers with exponents at least $q$. In particular one may
take any $c<\log 2$ for squares, and any $c<7/6$ for all powers with
exponent at least three. For one word through $N!$, all but
$O_{q,\epsilon}(\log^2(2N))$ of its occupied prefix endpoints $i$ satisfy
$$
                 \log L(A_i)\ge(\kappa-\epsilon)i.                       \tag{2}
$$
For squares $L(A_i)$ is the squarefree part of the prefix.

## 2. An upper bound in one class

The functions above satisfy $f(0)=0$, $0\le f(j)\le q-1$,
$j+f(j)\ge q$ for $j>0$, and $j+f(j)$ is nondecreasing.
These are the checks `full_next` and `power_next`.

Set $M=n!$, $g=\gcd(A,M)$ and $R=\prod_{p\mid A,\ p\nmid M}p$. Then
$$
     L(M)\mid (M/g)^{q-1} L(g),\qquad
     R^q g L(g)\mid A L(A).                                             \tag{3}
$$
For the first statement, at a prime where the order drops from $M$
to $g$, the factor $(M/g)^{q-1}$ alone covers the cost. At the other
primes the required orders are unchanged. For the second statement,
outside $M$ every positive completed order is at least $q$. Inside
$M$ use monotonicity. These are `multiplier_dvd` and `completed_radical`.

Let
$$
 T=\log(M/g),\qquad W=(q-1)T+\log L(g).
$$
Both are constant on the residue class. By (3),
$W\ge\log L(M)$ and $T\le W$. Suppose $\log L(n!)=(\kappa+o(1))n$,
proved below. For (1) we may then fix a constant $\delta>0$ such that
$\log(A L(A)/M)\le(1-\delta)W$ eventually, uniformly in the class.
The second divisibility in (3) gives
$$
              q\log R\le T+\log(A L(A)/M)-\log L(g)
                         \le qT-\delta W .
$$
The [progression proof, Section 3](POWERFUL_PREFIXES.md#3-counting-in-the-progression)
now applies verbatim with the parameter there equal to $2\delta/q$,
since $\log\operatorname{rad}(M)=O_q(W)$, $0\le T\le W$,
$\log(A/M)\le W$ and $\log R\le T-\delta W/q$.
This proves (1). The proof of that section after (3) uses only these
height and radical bounds and the fixed common modulus.

## 3. The threshold

For fixed $J\ge2$ and $n$ sufficiently large, primes above $n/J$
have order $\lfloor n/p\rfloor$ in $n!$. The smaller primes contribute
at most $(q-1)\vartheta(n/J)$ to $\log L(n!)$. The prime number
theorem, first with $J$ fixed and then $J\to\infty$, gives
$$
 \lim_{n\to\infty}\frac{\log L(n!)}n
                  =\sum_{j\ge1}\frac{f(j)}{j(j+1)}=\kappa.
$$
For $q$-full integers the sum telescopes to
$q-\sum_{j=1}^q1/j$. For squares it is the alternating harmonic
series, hence $\log 2$.

For $c>\kappa$, the integers $n!L(n!)t^q$ are all admissible
multiples of $n!$. Those with $1\le t\le\exp((c-\kappa)n/(2q))$
satisfy (1) for large $n$. This shows sharpness for the progression
bound. The construction imposes no binary factorial digit restriction.

## 4. Passing to the factorial digits

For the variable digits in Section 1, every sum lies in one class
modulo $n!$ and is at most $n!\exp((c+o(1))n)$, so use (1) at a
slightly larger constant below $\kappa$. Factorial dominance gives
injectivity. For the prefix estimate, take $0<\epsilon<\kappa$.
In windows starting at $n$ of length
$\lfloor\epsilon n/(4\log n)\rfloor$, each failure of (2) satisfies
$\log(A_iL(A_i)/n!)\le(\kappa-3\epsilon/4+o(1))n$.
This gives a bounded count per window as above. There are
$O_\epsilon(\log^2(2N))$ windows by dyadic subdivision.

[Exact checks](../experiments/next_order.py) cover both rules for
$q=2,\ldots,9$. They test (3) on 640000 pairs and check the
construction for 28800 admissible multiples. The examples concern only
the underlying progression.
