# Eight exponent lists excluded at d = 143

Write $S=14!+17!+24!+143!$, $D=959920164403200$ and $Y=S/D$.
For $H=2^{44}$ every prime dividing $Y$ exceeds **$192H=3377699720527872$**.
This computer-assisted bound is unconditional. The full question of
whether $S$ is powerful remains open.

## Why the first seven blocks suffice

Let $k=186H$ and $L=182126\cdot10^{18}$. Two strict comparisons give
the reduction.

$$
 (180H)^{15}<Y<k^{15},\qquad
 (180H)^9L^4<Y<k^9L^4.
$$

The first inequality on the right gives $\Omega(Y)\le14$, counting
prime divisors with multiplicity. In particular, the largest prime
of $Y$ exceeds $41167198360928285=\lfloor Y^{1/14}\rfloor$, even
without assuming powerfulness. This decides which side of the
[previous largest-prime gap](min14_peak143.md) is possible.
All seven lists of weight 15 are excluded.

For $Y=a^3 b^4=b(ab)^3$, the [completed cubic sieve](min14_cubetail143.md)
gives $b>L$. If $a$ had at least three prime factors with multiplicity,
we would have $Y>k^9L^4$. Thus **3334 is also impossible**. The
[unit records](min14_weight143_units.csv) first cross both thresholds
at $186H$. The last record extends the prime bound to $192H$.

| Exponents | Removed orders | Original 50 |
|---|---:|---|
| 222333 | 20 | yes |
| 23334 | 20 | yes |
| 3334 | 1 | yes |
| 22335 | 30 | no |
| 2337 | 12 | no |
| 2355 | 12 | no |
| 3345 | 12 | no |
| 357 | 6 | no |

In the [current table](min14_weight143_orders.csv), digits in an
order are exponents at increasing primes. Of the original 50 canonical
coprime square-cube lists **27 remain with 158 orders**, down from
30 and 199. Overall **52 lists in seven families remain with 307
orders**, down from 60 and 420. No condition on a ratio or on how
close the primes are is used. A surviving order is only a necessary
condition.

## Restrictions on the two bases

Both bases in every $Y=a^3 b^4$ are squarefree with at most two prime
factors each, including when they share a prime. Indeed $Y$ is neither
a square nor a cube by the [non-power tests](min14_live143.md), so
$a,b>1$. We already bounded $\Omega(a)$. Also $\Omega(b)\ge3$ would
force $\Omega(Y)\ge15$. If $a$ were a prime square, $Y$ would be a
square. If $b=p^2$, then $Y=p^2(ap^2)^3$, so
$p>Z=6500\cdot10^{18}$ by the [second cubic scan](min14_cube6500.md).
For composite $a$ this contradicts $k^6Z^8>Y$. For prime $a$ use
$Y=a^3p^8$ and the [eighth-power bound](min14_twobase143.md)
$a>841000\cdot10^{18}$, again giving $a^3p^8>Y$.
The five possible lists are 34, 334, 344, 3344 and 347.

Consequently, in **every** $Y=x^2y^3$ with $\Omega(y)\ge3$, the
square base $x$ is either prime or a product of two distinct primes.
In fact $2\Omega(x)+3\Omega(y)\le14$ gives $\Omega(x)\le2$.
If $x=p^2$ we would have $Y=y^3p^4$, contradicting the bound on the
cube base just proved. These arguments allow common factors.

### Three canonical lists with a common restriction

In particular $\Omega(y)=4$ forces $x$ to be a prime and
$y$ to contain four prime factors counted with multiplicity.
Write $Z=6500\cdot10^{18}$ and $K=192H$. The same second cubic
scan gives $x>Z$. For every prime $q$ dividing $y$ we have

$$
 x^2 < Y/K^{12},\qquad q^3 < Y/(Z^2 K^9).
$$

Hence $x\le134937592297110235738705$ and
$q\le25513347127716551$. In particular $x>254768q$ for every
such $q$. Thus $x$ is the largest prime of $Y$ and is coprime
to $y$. The three surviving lists admitting this representation
are **23333, 2336, 239**, with precisely the orders 33332,
3362, 3632, 6332, 392 and 932. All six require the same interval
for the largest prime. This is a necessary condition only.

## A fifth-power gap

The exceptional list 357 from the [earlier comparison](min14_radical143.md)
is gone. If $S$ is powerful then

$$
 \operatorname{rad}(Y)^5>8447037Y,\qquad
 \operatorname{rad}(S)^5>214904714401330S.
$$

For each surviving word $e$ let $M=\max e_i$ and $h_i$ be the
[ordered prime lower bounds](min14_wheel143.md) with the new minimum
$192H$ and the [cubic bound](min14_cubetail143.md). For
$Y=\prod p_i^{e_i}$ the checker raises
$Y\prod h_i^{M-e_i}\le\operatorname{rad}(Y)^M$ to the fifth power.
It compares the result with $(8447037Y)^M$ by integer arithmetic.
Use $\operatorname{rad}(S)=30030\operatorname{rad}(Y)$ for the second
inequality. If every exponent in a powerful $Y$ is odd, the table
now leaves just 35, 335 and 355.

## Products and verification

The [new raw rows](min14_weight143.csv) contain both residues and
inverses modulo $Y$ for the two products

$$
 P_s(n)=\prod_{i=0}^{n-1}(6(24H+i)+s),\qquad s\in\{1,5\}.
$$

The first stream was complete before an interruption. The first six
data rows of the second stream were saved and compared byte for byte
with its completed rerun. The two progressions share the 13 cuts
$2^{16},2^{24},2^{32},2^{40},2^{42},H,2H,\ldots,8H$.
Multiply the previous unit at $144H$ by both products. Every prime
above $144H$ through $144H+6n$ occurs in one of them. A checked
inverse of the combined product proves the endpoint prime bound
once the products have been established. These records are unit
products, distinct from exact factorial residues.
The [additional odd products](min14_exact143.md) reconstruct
the exact factorial at 192H from the same unit records.

The [checker](min14_weight143.py) rebuilds all words of weight at
most 14 with exponent gcd one and parts at least two. It reuses the
earlier single-prime bounds and obtains the same set at $186H$ and
$192H$. The [tests](min14_weight143_tests.py) instead take the prior
420 orders and apply only the two new comparisons. They also check
all assignments to the two bases, reconstruct the products by
quotients of successive rows and test damaged records.

## Replay

Follow the [144H replay](min14_peak143.md#checking-the-prime-bound)
first. Keep long.csv and the directories named by r and w. From
experiments run the following on 64-bit Linux with GMP.

    set -eu
    for s in 1 5
    do
      "$w/run" 6 "$s" 24 32 --small > "$w/small.6.$s.24.32"
      "$w/run" 6 "$s" 24 32 > "$w/x.6.$s.24.32"
    done
    python3 -SO min14_weight143.py long.csv "$r" "$w"
    python3 -SO min14_weight143_tests.py

Running the first checker without arguments checks only the archives.
Reproduce the [cubic sieve](min14_cubetail143.md) and the older
power-class computations separately for their inputs.
