# Counting when the remaining root is small

**Elementary paper proof for review.** This finishes the scale estimate
in [Counting after removing a forced divisor](COMMON_POWER.md).
The [Lean file](../spectral/SmallScale.lean) checks the selection and
diameter inequalities and a two-sided bound for a factorial ratio.

## 1. Result

Let $X=n!$, $B\ge1$, $q\ge2$ be integers and set
$$
                 R=\frac{\max(0,\log(X/B))}{q\log n}.
$$
Count binary factorial words with maximum $n$ and sum $F=Bz^q$,
where $z$ is a positive integer. Uniformly, as $R\to\infty$,
the count is at most $2^{R/2+o(R)}$. For bounded $R$ the count
is bounded. In particular for **each** fixed $\epsilon>0$ a bound
valid throughout is $C_\epsilon 2^{(1/2+\epsilon)R}$, with no
dependence of the constant on $q$ or $B$.

Only $R\to\infty$, $R=o(\sqrt n)$ remains after the
[large and transition ranges](COMMON_POWER.md#3-uniform-counting-on-the-scale-of-the-root).
In this range write $W=\min(R,n/R^2)\to\infty$. We prove the
quantitative upper exponent
$$
           \frac R2+O\left(R\frac{\log\log W}{\log W}\right).
$$
For bounded $R$, fixing the highest $\lceil 2R+2\rceil$ bits gives
uniqueness by the first derivative estimate, also if $B>X$.

## 2. Selecting positions with separated signed sums

Use the notation of the [column proof](COLUMN_SUMS.md) with cutoffs
$$
         L=n-\lceil R\rceil-2,\qquad M=n-\lceil R/2\rceil-2.
$$
Every factorial ratio $(n-t)!/X$ for $0\le t\le 5R+20$ equals
$n^{-t}\exp(O(t^2/n))$. Consequently
$n^R L!/X=O(n^{-2})$ and $n^R(M!/X)^2=O(n^{-4})$.
Fix the exterior above $M$. Solutions are determined by the middle
digits in $(L,M]$ by the derivative bound of the common divisor proof.
Put
$$
 k=\lfloor (\log_3 W)/4\rfloor,\qquad
 H=8R\log_2(k+1)/k,\qquad T=\lfloor H/(8\cdot 3^k)\rfloor .
$$
We work for sufficiently large $W$. In particular $k\to\infty$,
$k=O(\log R)$, $H\gg R/\log R$ and $T\to\infty$.

Suppose at least $2^H$ middle words survive. The tree argument of
[Section 3](COLUMN_SUMS.md#3-extracting-rows-with-separated-leading-positions)
with heaviness threshold $2^{H/3}$ gives a level fixing $(J,M]$
with at least $2^{H/2}$ heavy prefixes. Indeed the loss in finding a
common level is only $O(R)$ as a factor. The reference path thus has
at least $H/2$ branching positions. Write $D$ for their deficits
$n-p$.

Choose $k$ deficits $h_i=n-p_i$ from $D$ with
$$
      \left|\sum_i \sigma_i h_i\right|>T
       \quad (\sigma\in\{-1,0,1\}^k,\quad \sigma\ne0).                  \tag{1}
$$
At each step exclude the integers within $T$ of every signed sum of
the previous choices including zero. There are at most
$3^{k-1}(2T+1)<H/2$ excluded integers. The last nonzero sign in any
combination proves (1). This uses `avoid_signed_sums`.
Take the corresponding alternative rows of the tree, each still
with at least $2^{H/3}$ choices, and the common reference $F_*$.

## 3. The first correction after cancellation

Suppose two different tuples have equal totals on $(L,J]$.
Use the exact equation $E+\sum_i Z_i=0$ from
[Section 5](COLUMN_SUMS.md#5-column-totals-determine-the-entire-tuple).
Indeed for $f(s)=(s/B)^{1/q}$ the integer root difference sum has
absolute value $O(k n^{-2})=o(1)$ with absolute implied constant.
For each differing row let $j_i$ be its leading differing column,
$a_i=h_i+n-j_i$, and put $a=\min_i a_i$. All $a_i$ lie between
$0$ and $2R+6$. With $\lambda=1-1/q$,
$$
            Z_i=\pm\lambda\,p_i!j_i! / X\,(1+O(1/n)).
$$
This estimate is uniform in the number of rows. Each of the two
digit differences has a leading bit and relative error $O(1/n)$.
The same holds along the segment in the row. On $[X,X+2(n-1)!]$
the ratio $f''(s)/f'(F_*)$ equals $-(\lambda/X)(1+O(1/n))$
uniformly in $q$, by the explicit derivative.

Divide by $(n-a)!$. Rows with $a_i>a$ contribute $O(k/n)$ in total
by the factorial ratio estimate. For a row attaining $a$, put $h=h_i$.
Then
$$
 \frac{(n-h)!(n-a+h)!}{X(n-a)!}
  =\prod_{v=0}^{h-1}\left(1-\frac{a-h}{n-v}\right)
  =1+\frac{h^2-ha}{n}+O(R^4/n^2).
$$
For a sharper bound put $d=a-h$ and call the product $P(h)$
with $d$ held fixed. Then
$
   0\le 2(n-1)(nP(h)-n+hd)\le h(h-1)d(d-1).
$
Indeed $P(0)=1$, $(n-h)P(h+1)=(n-h-d)P(h)$ up to $h+d<n$.
For $e_h=nP(h)-n+hd$, the recurrence becomes
$(n-h)e_{h+1}=(n-h-d)e_h+hd(d-1)$. Induction gives the
two inequalities, with slack $h(h-1)d(d-1)(d-2)\ge0$ after
clearing the factor $n-h$ in the upper bound. This is `falling_correction`.
Thus $|E|/(n-a)!=O(k)$. As $k=o(n)$,
any largest nonzero coefficient of $E$ above $n-a$ would give a
ratio at least $(n-a+1)/2$ by factorial dominance. The contribution
of $E$ is therefore an integer $c$, $|c|\le k$, up to $O(k/n)$.

Let $\sigma_i$ be the sign of $Z_i$ on the rows attaining $a$ and
zero elsewhere. Multiplying by $n$ gives the following necessary
condition, for an absolute constant $C$:
$$
 \left|nc+\lambda\sum_i \sigma_i(n+h_i^2)
              -a\lambda\sum_i\sigma_i h_i\right|
       \le C k(1+R^4/n).                                                \tag{2}
$$
The constant term can be arbitrarily close to zero. The slope in $a$
has absolute value at least $T/2$ by (1), including for varying $q$.

## 4. Freezing before taking tuples

For each of at most $(2k+1)3^k$ patterns $(c,\sigma)$ with
$\sigma\ne0$, the integers $a$ satisfying (2) have diameter at most
$4Ck(1+R^4/n)/T$ by `affine_diameter`. In row $i$ freeze every
column $j\in(L,J]$ for which $h_i+n-j$ is one of those integers.
The rule only depends on the pivots and parameters. It costs at most
$$
      O\left(k 3^k\left(1+\frac{k(1+R^4/n)}{T}\right)\right)=o(H)
$$
columns per row. Indeed after division by $H$ this is bounded by
a polynomial in $k$ times
$$
              3^k/R + 9^k(1/R^2+R^2/n)=O(W^{-1/2})
$$
before the polynomial factor, since $3^k\le W^{1/4}$.

Fixing a most frequent pattern in each row leaves at least $2^{H/4}$
choices there. A collision would require a differing column in a
row attaining $a$ to have been frozen. Hence column totals are
injective, which would give $2^{kH/4}\le(k+1)^{J-L}\le(k+1)^R$
for large $R$. This contradicts the choice of $H$ and proves the
stated bound after counting exteriors.

[Finite checks](../experiments/small_scale.py) test separated pivots,
the exact factorial product and its first correction, and the
confinement of integer solutions of (2). The proof of the uniform
asymptotics and the tree argument are on paper. The bound still
allows single solutions at arbitrarily large indices.
