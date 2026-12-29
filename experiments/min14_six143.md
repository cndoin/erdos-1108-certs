# A factorial at 30H and prime orders at 143

Let $S=14!+17!+24!+143!$, $D=959920164403200$, $Y=S/D$,
$H=2^{44}$ and $K=30H=527765581332480$.
The [new factorial residue and inverse](min14_six143_factorials.csv)
give $\gcd(K!,Y)=1$. Thus **every prime divisor of $Y$ exceeds $K$**.
The proof below concerns this single sum.

Write $\rho=\operatorname{rad}(Y)$ and $T_j=\operatorname{rad}(S)^j/S$.
By the [small valuations](min14_sum143.md), $S$ and $Y$ are powerful
together and $\operatorname{rad}(S)=30030\rho$.
Under the hypothesis of powerfulness the new bound gives

* $Y<2304\rho^5$ and $T_5>11042$.
* If $|T_4-1|\le 4\cdot10^{-26}$ the only possible orders by increasing
  prime are **237, 273, 327, 372, 283, 823**. In the canonical family
  only **283 and 823** remain. The [older narrow comparison](min14_trace143.md)
  left ten orders even at $10^{-33}$.
* For the [original 50 canonical lists](min14_cube6500_lists.csv)
  suppose $0.939\le T_j\le 2$ for an integer $j\ge2$. The following
  alternatives cover all cases. In each row $p,q,r$ denote distinct primes.

| $j$ | Shape of $Y$ | Orders | Unordered products of two nontrivial perfect powers giving $S$ |
| --- | --- | ---: | ---: |
| 3 | $p^2 b^3 r^4$, $b$ a product of one to three distinct primes coprime to $pr$ | 16 | 2 |
| 4 | $p^2 q^3 r^8$ | 2 | 4 |

In the first row $33<p/r<71$ and $|T_3-1|>9\cdot10^{-32}$.
In the second row, writing the square as $P$ and the cube as $Q$,
two products have $P>10^{61}Q$ and two have $Q>10^{88}P$.

Here the canonical family consists of $Y=A^2B^3$ with coprime
positive bases. A representation with common factors in the bases
does not by itself put $Y$ in that family. No proximity to a power
of the radical is assumed globally. The [updated table](min14_six143_orders.csv)
retains 61 lists in 422 orders, including 30 of the original 50 lists
in 200 orders. This leaves powerfulness at 143 undecided.

## Extending the fixed factorial calculation

Write $F_i=(iH)!$ and $W=2^{40}=H/16$. Use the
[original long computation](min14_frontier143.md) for $1\le i\le27$.
Put

$$
 C=\prod_{s\in\{1,5\}}\prod_{j=64W}^{80W-1}(6j+s).
$$

These are exactly the terms of $(24H,30H]$ prime to six.
Multiples of two give $2^{3H}F_{15}/F_{12}$, multiples of three give
$3^{2H}F_{10}/F_8$, and their intersection gives $6^H F_5/F_4$.
Consequently

$$
 F_{30}=F_{24} C\,12^H\frac{F_{15}F_{10}F_4}{F_{12}F_8F_5}.
$$

All the denominator inverses are checked modulo $Y$. The factorial
archive preserves the entire old file through $27H$ byte for byte
and appends a single row at $30H$. It contains no separate residues
at $28H$ or $29H$.

The [progression records](min14_six143.csv) use start $t$, residue
$s$ and count $n$ for the product over $0\le j<n$ of $6(tW+j)+s$.
Each piece starts a fresh cumulative product. The last column below
specifies the inclusive last count in each piece.

| $s$ | Start $t$ | Last count divided by $W$ |
| ---: | --- | --- |
| 1 | 64, 66, 72 | 2, 6, 8 |
| 5 | 64, 69, 72 | 5, 3, 8 |

The starts at 64 use complete prefixes saved before an interruption.
Their earlier label 4 counted units of $H$. Only this
column was converted, since $4H=64W$. Reverting that label reproduces
the two old file digests. Both original starts requested longer streams
with the same sample width and interpolation. The other four pieces
start at the next uncovered indices or at the shared cut $72W$.
Every piece has controls at $2^{16},2^{24},2^{32}$ and a record at
each multiple of $W$, for 18 controls and 32 large records. Each
contains the residue and its inverse. No unfinished output enters $C$.

There is a shorter way to verify the **prime bound alone**. Use
only the original $F_{27}$ and both new starts at 72. For $1\le i\le8$
the [eight unit products](min14_six143_units.csv) give a residue
and inverse for

$$
 U_i=F_{27}\prod_{s\in\{1,5\}}\prod_{j=72W}^{(72+i)W-1}(6j+s),
 \qquad K_i=27H+6iW.
$$

Every prime in $(27H,K_i]$ occurs in that product because it is
coprime to six. Hence $\gcd(U_i,Y)=1$ excludes all primes up to $K_i$,
including $K_8=30H$. These are unit products, distinct from the
factorial records. This argument is independent of the recovered pieces
at 64. Both calculations share the two streams starting at 72.

The [driver](min14_six143.cpp) uses the unchanged
[interpolation routine](min14_factorial143.cpp). For fixed $t,s$,
start the degree-one polynomial at the samples $6tW+s,6tW+s+6$.
For $f_d(i)=\prod_{j=0}^{d-1}(6(tW+id+j)+s)$ the doubling rule is
$f_{2d}(i)=f_d(2i)f_d(2i+1)$. Interpolate the first $d+1$ samples
through index $4d+1$ at each doubling. With $w=2^{20}$ multiply the
values of $f_w$ in order and save every $w$ samples, since $w^2=W$.
The earlier unit and coefficient bounds apply to these polynomials.
The driver checks direct samples in the doubling and at every large
boundary. The reduced run with $w=512$ checks every sample directly.

The [checker](min14_six143.py) compares the original long output
with the old archive, checks the $4H$ prefix and the $20H,21H,27H$
digests, and compares all six streams with the combined archive.
The [tests](min14_six143_tests.py) recover individual products by
dividing consecutive records, check the interval identity before
cancelling common multiples, and directly multiply through $2^{24}$
at each start. The reduced runs also have 38 cumulative records
checked by direct multiplication in Python. Digest and inverse
checks alone cannot establish the large product values.

## The size thresholds

Assume $Y$ powerful with prime exponents $e_i$ and primes $p_i$.
Put $E=\sum_i(e_i-2)$ and $u=Y/\rho^2$. Since $Y$ is nonsquare,
$E>0$ and $u>K^E$. Set $a=325325$, $b_0=384$, so

$$
 T_3=\frac{65\rho^3}{2304Y},\qquad
 T_4=\frac{a\rho^4}{b_0Y}=\frac{aY}{b_0u^2}.
$$

If $E\ge8$, then $T_4<aY/(b_0K^{16})<0.939$. At $29H$ the same
upper estimate exceeds 1. The four lists with $E\ge8$ are 239, 257,
347 and 357. This removes 392, 932, 572 and 752 from the previous
narrow range at $S$.

By the [fifth-power comparison](min14_radical143.md), $Y\ge\rho^5$
forces $Y=p^3q^5r^7$. Then $Y/\rho^5=(r/p)^2$ and
$(r/p)^7=Y/(p^{10}q^5)<Y/K^{15}<48^7$. This gives both fifth-power
claims since $30030^5>11042\cdot2304D$. As $T_2<1/K$ and $T_j$
increases with $j$, only 3 and 4 can meet the stated range.

In 2234 write $Y=P_0^2b^3r^4$ with $P_0$ the product of two primes
and $b$ the prime of exponent three. Use the
[squarefree bound](min14_order1400.md) $b>L=1400\cdot10^{18}$.
Then

$$
 T_3^4=(65/2304)^4P_0^6 b^3/Y>(65/2304)^4K^{12}L^3/Y>2^4.
$$

This eliminates the entire list from the factor-two range at $T_3$.
The last inequality also fails with $29H$ substituted for $K$.

Three other orders have a short comparison. Put $v=2304T_3/65$.
For 34233 and 43233, $Y=p^2b^3r^4$ with $v=p/r$. Two of the
three primes in $b$ exceed $p$. For any verified floor $k$ this gives
$Y>k^3p^8r^4>k^{15}v^8$. For 25233 use $Y=p^2q^5r^2s^3t^3$
in increasing prime order. Here $v=pr/q^2<r/q$ and
$Y>k^2 q^5r^8>k^{15}v^8$ as well.

The eight products allow the thresholds to be located within the run.
Each row gives the first $K_i$ at which the stated comparison works.
The immediately preceding product bound is insufficient in each row.

| $i$ | Prime floor $K_i$ | Consequence |
| ---: | ---: | --- |
| 4 | 501377302265856 | $T_3<0.939$ in 25233, 34233, 43233 |
| 7 | 521168511565824 | $T_3>2$ in 2234 |
| 8 | 527765581332480 | $T_4<0.939$ for $E\ge8$ and the narrow 345 comparison below |

## Checking the orders

The [order checker](min14_six143_orders.py) repeats the
[ordered comparisons](min14_trace143.md) at both factorial bounds.
Here a word specifies exponents of $Y$ in order of increasing prime.
Blank cells in a range column mean no order passes that test.

| Column | Range | Orders at $27H$ | Orders at $30H$ | Canonical at $30H$ | Orders lost |
| --- | --- | ---: | ---: | ---: | --- |
| S3_half | $1/2\le T_3\le2$ | 57 | 56 | 18 | 2234 |
| S3_band | $0.939\le T_3\le2$ | 57 | 53 | 16 | 2234, 25233, 34233, 43233 |
| S4_band | $0.939\le T_4\le847$ | 17 | 13 | 2 | 392, 932, 572, 752 |

For each order use the running maxima $h_i$ of the strict prime
floors, including the factorial floor. For positive integers $m,n$
write $v_i=n-me_i$. Then

$$
 T_j^n=(30030^j/S)^n Y^{jm}\left(\prod_i p_i^{v_i}\right)^j.
$$

Take $(m,n)=(1,e_i)$ for each $i$. If the $v_i$ are all nonnegative
or all nonpositive, use $h_i$ for a lower or upper bound respectively.
Also take $(m,n)$ to be the length and exponent sum of each suffix.
For these tests expand each prime as the factorial floor times the
successive prime ratios, starting at that floor. Apply the same sign
test to the suffix sums of $v$. Compare by integer powers. As an
independent check, enumerate the vertices after taking logarithms,
fixing all but one consecutive block of equal coordinates at lower
bounds as in the earlier proof. Both checks give the same decisions.

For the canonical $T_3$ rows only 234, 2334 and 23334 remain.
Thus $Y=p^2b^3 r^4$, $b>L$, $T_3=65p/(2304r)$. This gives the
claimed bounds on $p/r$. If $|T_3-1|\le\epsilon=9\cdot10^{-32}$,
then $r^6<65^2Y/(2304^2(1-\epsilon)^2L^3)$, hence
$2304r\epsilon<1$. But $|65p-2304r|\ge1$.

For 238 write $Y=p^2 q^3 r^8$. Here $q>L$ and
$T_4^2Y=(a/b_0)^2p^6q^5$. Thus $T_4\le2$ gives
$q^5<4b_0^2Y/(a^2K^6)$. The [two lifts](min14_sum143.md)
from $Y=x^2y^3$ to $S=(ux)^2(vy)^3$ use $(u,v)=(3120,462)$
or $(390,1848)$. The two choices of bases give

$$
 \frac P Q=\begin{cases}
 u^2Y/(v^3q^6)>10^{61} & (x,y)=(pr^4,q),\\
 (u/30030)^4 T_4/q^4<10^{-88} & (x,y)=(pr,qr^2).
 \end{cases}
$$

In the cubic row the only allocation is $(x,y)=(pr^2,b)$.
The valuations of $S$ force a square and a cube in every product of
two nontrivial perfect powers, so these counts exhaust all products.

## A wider interval with only six orders

Put $N=25\cdot10^{24}$ and suppose $|T_4-1|\le 1/N$.
The 13 orders in S4_band belong to 27, 35, 227, 237, 238, 345 and 355.

* In 27 and 227 use $T_4=aY/(b_0r^{10})$ for the prime of exponent
  seven. At $t=\lfloor(aY/b_0)^{1/10}\rfloor$ the checks give
  $(N+1)b_0t^{10}<NaY<(N-1)b_0(t+1)^{10}$.
* In 35, 345 and 355 take $P_0,Q_0$ to be the products of the primes
  of exponents three and five respectively. Set $X=aP_0$, $Z=b_0Q_0$,
  $M=a^3 b_0^5 Y$. Then $T_4=X/Z$ and $X$ is odd while $Z$ is even.
  Therefore $Z\ge N$ and $X\ge N-1$. In 345 the fourth-power prime
  implies $M>K^4(N-1)^3N^5$, but the strict reverse inequality holds.
  This comparison fails with $29H$.
* In 35 and 355 we have $M=X^3Z^5$. Since
  $(N\cdot10^8)^8(N-1)^3>MN^3$, we get $|X-Z|\le Z/N<10^8$.
  Put $\delta=X-Z$, $J=3X+5Z$ and $z=\lfloor8M^{1/8}\rfloor$.
  Weighted AM-GM gives $J\ge z+1$. In
  $(J+5\delta)^3(J-3\delta)^5=8^8M$ the linear term cancels. Hence

$$
 J^8-8^8M \le \sum_{i=2}^8 \binom8i (5\cdot10^8)^i J^{8-i}.
$$

After division by $J^6$ the left side increases and the right side
is nonincreasing. Direct integer comparison gives the strict reverse
inequality already at $z+1$. Thus only the four orders of 237 and
the two orders of 238 in S4_band can survive, as recorded in S4_narrow.

## Replay

Use 64-bit Linux with GMP, GCC and Python 3.11 or later. Reproduce
the earlier certificates linked above, including the original C++
long output saved as long.csv. From the experiments directory run

    set -eu
    g++ -std=c++17 -O3 -march=native min14_six143.cpp -lgmpxx -lgmp -o step30
    r=$(mktemp -d)
    for row in '64 2 1' '66 6 1' '72 8 1' '64 5 5' '69 3 5' '72 8 5'
    do
      set -- $row
      ./step30 "$1" "$2" "$3" --test > "$r/test$1.$3"
      ./step30 "$1" "$2" "$3" > "$r/x$1.$3"
    done
    python3 -S -O min14_six143.py long.csv "$r"
    python3 -S -O min14_six143_orders.py
    python3 -S -O min14_six143_tests.py

For an additional check with Node.js and no project imports, run

    node min14_six143_audit.cjs long.csv "$r"

This [BigInt check](min14_six143_audit.cjs) takes the same raw outputs
in a different order and verifies the eight products and the factorial
identity with the old inverses. It shares the C++ computations.

Running the first Python checker without arguments checks only
archived data. The two later programs use the archives as input.
