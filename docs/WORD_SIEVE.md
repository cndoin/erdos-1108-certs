# A sieve with a separate prime list for each short word

**Unconditional analytic proof for review.** Fixing a short word before
removing primes permits a longer interval of offsets. We then pay for
every word in the final count. Two finite parts of this estimate are
[checked in Lean](../spectral/MomentEvent.lean).

## 1. Result

Let $E(X)$ count the positive integers $m\le X$ for which a finite
signed sum of distinct positive-index factorials of minimum $m$ has
absolute value a perfect power of **any** exponent $q\ge2$. For some
absolute $c>0$ and all sufficiently large $X$,
$$
           E(X)\ll X\exp\left(-c\sqrt{\frac{\log X}{\log\log X}}\right).
                                                                         \tag{1}
$$
In particular this includes squares of unrestricted support. It improves
the power $1/3$ of $\log X$ in the [previous sieve](OFFSET_SIEVE.md).
It neither proves finiteness nor counts completions for any given
minimum. The method uses the common exponent, so it does not apply
to powerful numbers with unrestricted prime orders.

Work with uniform $m$ in $[X,2X)$ and put
$$
 L=\log X,\quad B=4e^{100},\quad C=2Be^{20},\quad
 H=\left\lfloor\frac{10^{-5}}{\sqrt B}\sqrt{\frac{L}{\log L}}\right\rfloor ,
 \qquad k=10H .
$$
The constants give a very large implicit onset. All estimates below
are asymptotic. In particular $\log L=o(H)$.

## 2. First choose the word

Change the sign if necessary so the lowest digit is 1. Fix a word
$b=(b_1,\ldots,b_{H-1})$ of digits in $\{-1,0,1\}$ at the next offsets.
Leave the entire tail from $m+H$ arbitrary. For $3\le h\le H$, put
$$
     E_h=1+\sum_{j=1}^{h-1} b_j(-1)^j\frac{(h-1)!}{(h-1-j)!}.
$$
As in [the offset test](OFFSET_SIEVE.md#2-primes-working-for-every-choice-of-digits),
$E_h\equiv1\bmod(h-1)$ and $0<|E_h|\le3(h-1)!$.
Use the two prime bands
$$
                   (L^4,L^B],\qquad (L^{2B},L^C].
$$
From both remove primes dividing $\prod_{h=3}^H E_h$ for **this word**.
Their total reciprocal mass is
$\ll L^{-4}H^2\log H=o(1)$, uniformly in the word. A retained prime
is a hit if $p\mid m+h$ for some $3\le h\le H$. At a hit the
normalized sum modulo $p$ is $E_h$, which is nonzero. Thus a power
requires $q\mid v_p(m!)$ at every hit, regardless of the tail.

Write $Y$ for the number of hits in one band and $\mathcal P$ for
its retained primes. Since $p>H$, each hit uses $H-2$ distinct
classes. The respective model means $\mu=\sum_{p\in\mathcal P}(H-2)/p$
are $(100+o(1))H$ and $(20+o(1))H$ by the prime reciprocal formula.
For $0\le j\le400H+1$ we have
$$
 \mathbb E\binom Yj=
    \sum_{\substack{J\subseteq\mathcal P\\|J|=j}}
    \prod_{p\in J}\frac{H-2}{p}+O(e^{-L/2})
       \le \mu^j/j!+O(e^{-L/2}).                                       \tag{2}
$$
Indeed the total rounding error on the CRT classes is
$O(X^{-1}(|\mathcal P|H)^j)$ and $CH\log L=o(L)$.

## 3. Few hits

Apply the [even Taylor truncation](OFFSET_SIEVE.md#3-a-lower-bound-on-the-number-of-hits)
with $s=1/4$ and degree $400H$. By (2) the expectation of this upper
polynomial differs from that for independent hits by $O(He^{-L/2})$.
The truncation error in the independent model is at most
$(\mu/4)^{400H+1}/(400H+1)!=O(e^{-100H})$ since $\mu\le101H$.
Thus
$$
                  \mathbb E(3/4)^Y\le e^{-\mu/4}+O(e^{-100H}).
$$
In the first band $\mu\ge99H$, so the probability of fewer than
$75H$ hits is $O((4/3)^{75H}e^{-99H/4})$. In the second $\mu\ge19H$,
so the probability of no hit is $O(e^{-19H/4})$. Both bounds are
$O(12^{-H})$.

In all other cases choose hits $p,r$ in the first and second bands.
The base digit sums satisfy
$$
          s_p(m)\ll L^{B+1}< L^{2B}-H\le s_r(m)\ll L^{C+1}
$$
for large $X$, using the units digit at $r$. If $q$ divides both
factorial orders it divides the positive difference of digit sums
by Legendre. Hence it suffices to sum over $2\le q\le L^{C+2}$.
The number of exponents costs only $\exp(o(H))$.

## 4. Cancellation on the first band

We spell out the scale change in the [joint digit estimate](DIGIT_CORRELATIONS.md).
For any $k$ distinct first-band primes, fix a progression modulo their
product $P$. If any one of the frequencies has distance at least $1/3$
from the integers, then
$$
 \left|\mathbb E_{m\text{ on progression}}
          e\left(\sum_i\theta_i v_{p_i}(m!)\right)\right|
                  \le e^{-20H},\qquad e(t)=\exp(2\pi i t).              \tag{3}
$$
Use the same short shift and carry moduli
$$
 R=\lfloor e^{L/(8k)}\rfloor,\quad
 M_i=p_i^{\lfloor L/(4k\log p_i)\rfloor},\quad
 \ell=\lfloor L/(16k\log p)\rfloor
$$
with $p$ any active base. Now $\log P\le kB\log L$ and
$k^2 B\log L\le10^{-8}L$. Thus $\prod_i M_i\le X^{1/4}$,
$\log M_i\ge L/(4k)-B\log L$ and $\log(PR/M_i)\le-L/(10k)$.
The number of progression terms is $X/P+O(1)$.
The error in (5) of the joint digit proof is therefore
$O(e^{-100H})$, since $L/k\gg H\log L$.
We also have $\ell\ge10^6 H$ eventually, by
$H^2 B\log L\le10^{-10}L$. Hence
$(99/100)^{\lfloor\ell/2\rfloor}\le e^{-100H}$ and
$p^\ell/R\ll e^{-L/(16k)}$. Inserting these estimates into the
averaged correlation and final Cauchy–Schwarz inequality there gives
(3). The higher band was used only to bound the exponent.

## 5. Paying for all words

For a fixed $q$ let $Y_q$ count the first-band hits at which
$q\mid v_p(m!)$. On a progression prescribing $k$ hits, majorize
the indicator of all $k$ divisibilities by the product of
$$
        w(v)=1/2+(1/4)e(\theta v)+(1/4)e(-\theta v),
                  \qquad \theta=\lfloor q/2\rfloor/q .
$$
These weights are nonnegative and equal one on multiples of $q$.
The all-constant term has coefficient $2^{-k}$ and every other
term uses (3), since $1/3\le\theta\le1/2$. The coefficients sum to
one. Average over the hit progressions and then sum over subsets.
By (2),
$$
       \mathbb E\binom{Y_q}k\le(2^{-k}+e^{-20H})
                            (\mu^k/k!+O(e^{-L/2})).
$$
On $Y_q\ge75H$, the binomial coefficient is at least $(65H)^k/k!$.
This incidence argument is `moment_event`. Since $\mu\le101H$,
$$
 \Pr(Y_q\ge75H)\le (101/130)^{10H}
      + e^{-20H}(101/65)^{10H} + O(e^{-L/3}).
$$
Even after multiplication by $3^H$, the first two terms are each
at most $4^{-H}$. For the first this follows from
$12\cdot101^{10}\le130^{10}$, checked in `ternary_cost`.
For the second use $e>2$.
The exceptions in Section 3 also cost $O(4^{-H})$ after this union.
The additional $\exp(o(H))$ factor for all exponents still leaves
$\exp(-\Omega(H))$. This proves (1) on a dyadic interval, hence
globally by summing those above $\sqrt X$ and counting smaller
minima trivially.

[The controls](../experiments/word_sieve.py) check 104,520 offset
evaluations, 175 moment inequalities and the numerical losses
by integer comparisons. The correlation and asymptotic estimates
are on paper. The [uniform exponent bound](INNER_ORDER.md) can be
stronger for large exponents of positive words.
