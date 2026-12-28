# The cube and fourth power of the radical at 143

Write
$$
S=14!+17!+24!+143!,\qquad
D=2^{11}3^5 5^2 7^3 11^3 13^2=959920164403200,\qquad
Y=S/D,\qquad F=65^2 77^3Y.
$$
The division is exact and $\gcd(D,Y)=1$. The integers $S,F,Y$ are
powerful together. Write $\rho=\operatorname{rad}(Y)$, the product of
**all** distinct prime divisors of $Y$. The squarefree part $b$ contains
only the primes with odd exponent.

There are two different results for the [original 50 lists](min14_cube6500_lists.csv).

* Among the 30 open canonical lists, 28 force $\rho>2.9\cdot10^{63}$.
  The other two force $\rho<9\cdot10^{61}$. In the latter range
  $b<K^2$ singles out $(2,3,8)$ and $b>K^2$ singles out $(2,3,9)$,
  where $K=27\cdot2^{44}$.
* All 30 force $|S-\operatorname{rad}(S)^3|>10^{216}$.
  Among all 61 lists, if the difference in absolute value is at most
  $10^{215}$, only **(2,3,5) and (2,2,3,5)** can occur.

There is no assumption that the difference is small. The total counts
of open lists remain 30 and 61. These are unconditional necessary
conditions, without a decision on powerfulness at 143.

## A fourth-power comparison on the canonical family

Use the [factorial bound](min14_frontier143.md) $p>K$ on primes of $Y$,
the [squarefree bound](min14_powerpairs143.md) $b>L=446\cdot10^{18}$,
the [cubic bound](min14_cube6500.md) $z>Z=6500\cdot10^{18}$ for
$Y=z^2 u^3$, and the [fourth-power bound](min14_cosets143.md)
$z>1800\cdot10^{18}$ for $Y=z^3 u^4$.

For maximum exponent at most 4, $\rho^4/Y=P^2 b$, where $P$ is the
product of the primes of exponent 2. If $P>1$ this exceeds $K^2L$.
Otherwise all exponents are 3 or 4 and $Y=b^3 u^4$.
With maximum 6 only 236, 2236 and 2336 occur. For these write
$Y=P^2 b^3 r^6$, where $r$ has exponent 6. We have $P>Z$ and

$$
 (P/r)^6=P^8 b^3/Y>Z^8 L^3/Y>4^6.
$$

Hence $\rho^4/Y=(P/r)^2 b>16L$. The 28 cases together give
$\rho^4/Y>1800\cdot10^{18}$.

In the other two cases $Y=p^2 q^3 r^j$ with distinct primes.
For $j=8$, $q=b>L$, so

$$
 \rho^4/Y=Y/(q^2r^{12})<Y/(L^2 K^{12})<1530543828697548.
$$

Also $Y>K^{10}b^3$ implies $b<41\cdot10^{27}<K^2$.
For $j=9$ we have $\rho^4/Y=Y/(q^2r^{14})<Y/K^{16}<1/167$
and $b=qr>K^2$. The lower and upper bounds on $\rho^4/Y$ differ by a
factor greater than $10^6$. On multiplying by $30030^4/D$, the 28
cases give $\operatorname{rad}(S)^4/S>1.5\cdot10^{24}$, and the other
two give $\operatorname{rad}(S)^4/S<1.3\cdot10^{18}$.

## Three scales for a square divisor

For each row let $M=dY$ and $c=\operatorname{rad}(d)$.
**For every positive integer $x$ with $x^2\mid Y$**, put $R=cx$.
Then $|M-R^3|>G_0$. This part does not require powerfulness or the
previous list calculations. If $Y$ is powerful, we can take $x=\rho$
and $R=\operatorname{rad}(M)$. The last two columns concern that choice.

| $M$ | $c$ | $d/c^3$ | $G_0$ for all such $x$ | $G_4$ for the 30 canonical lists | $G_5$ for the two-list conclusion |
| --- | ---: | ---: | ---: | ---: | ---: |
| $Y$ | 1 | 1 | $2\cdot10^{200}$ | $2\cdot10^{204}$ | $10^{202}$ |
| $F$ | 5005 | $1/65$ | $10^{209}$ | $10^{213}$ | $10^{210}$ |
| $S$ | 30030 | $2304/65$ | $2\cdot10^{214}$ | $10^{216}$ | $10^{215}$ |

Put $t=Y/x^2$, $e=d/c^2$, $u=et=M/R^2$ and $g=\gcd(2c,e)$.
Adapt the [weighted sum](min14_gap143.md) by removing this known
common divisor. Let $W=(2R+u)/g$ and $z=\lfloor(27M)^{1/3}/g\rfloor$.
The checks give $(gz)^3<27M<(g(z+1))^3$. In particular $W\ge z+1$ by

$$
 (gW)^3-27M=(R-u)^2(8R+u).
$$

If $|M-R^3|\le G_0$, then $A\le R\le B$ for
$A=\lfloor(M-G_0)^{1/3}\rfloor$ and $B=1+\lfloor(M+G_0)^{1/3}\rfloor$.
Since $R^2|R-u|\le G_0$, the right side is at most

$$
 \frac{G_0^2(8B+\lfloor M/A^2\rfloor)}{A^4}\le 3g^3 z^2 H,\qquad H=5\cdot10^{12}.
$$

The last comparison is checked with integers. If $W\ge z+H+1$, the
left side exceeds $g^3((z+H+1)^3-(z+1)^3)>3g^3 z^2 H$. Thus
$1\le h=W-z\le H$. Modulo 32, 9 and each prime from 5 through 599,
$Y$ is a unit. Every such $h$ must have the form

$$
 h\equiv (2c/g)i+(e/g)Y i^{-2}-z\pmod q,\qquad \gcd(i,q)=1.
$$

The two full [offset sweeps](min14_rad3.csv) give the same counts.

| $M$ | Through 23 | Through 97 | Through 157 | Through 599 |
| --- | ---: | ---: | ---: | ---: |
| $Y$ | 7862896974 | 10960374 | 84081 | 0 |
| $F$ | 6989241705 | 8014090 | 52477 | 0 |
| $S$ | 37275955995 | 42168373 | 288390 | 0 |

The [Python calculation](min14_rad3.py) combines 32, 9, 5, 7, 13, 19,
23 by modular inversion into representatives $1\le r\le P$ for their
product $P$. For $H=fP+s$ the bits represent $r+jP$ starting at $j=0$,
with $f+1$ bits for $r\le s$ and $f$ otherwise. The
[C++ calculation](min14_rad3.cpp) enumerates pairs $i^2 j=Y\bmod q$
directly and lifts by adjoining translates for 32, 9, 5, 7, 11, 13, 17.
It uses $0\le r<P$ with this different product and walks down from the
last representative at most $H$. There are
$\lfloor(H-r)/P\rfloor+\mathbf 1_{r\ne0}$ positive offsets in the class.

## From radicals to two exceptional lists

Now assume powerfulness and take $R=c\rho$. For each open list of
exponents $e_i$ use the [strict floors](min14_cube6500.py) $p_i>h_i$.
As the list is nonconstant, $m=\min e_i$ and $n=\max e_i$ give

$$
 \rho^n>Y\prod_i h_i^{n-e_i},\qquad
 \rho^m<Y/\prod_i h_i^{e_i-m}.
$$

The [table](min14_rad3_lists.csv) records all 50 original decisions
and 31 other open lists. The fourth-power column uses these same
comparisons to check the split above. In the last three columns
"below" forces $R^3<M/2$ and "above" forces $R^3>2M$. A middle entry
only means that the inequalities did not force either direction.

| Scale | Canonical below / middle / above | Other below / middle / above |
| --- | ---: | ---: |
| $Y,F$ | 11 / 3 / 16 | 22 / 7 / 2 |
| $S$ | 11 / 4 / 15 | 22 / 7 / 2 |

Both $G_4$ and $G_5$ are below $M/2$. The middle lists are 25, 225,
234, 235, 2225, 2235, 2334, 2335, 22335 and 23334, plus 2234 for $S$.
Digits here are exponents in sorted order. All have

$$
 Y=P^2 Q^3 r^j,\qquad j\in\{4,5\},\qquad
 \frac{M}{R^3}=\frac{\alpha r^{j-3}}{\beta P},\qquad
 \frac{\alpha}{\beta}=\frac{d}{c^3}\text{ in lowest terms}.
$$

Here $P,Q$ are the products of the primes of exponents 2 and 3 and
$r$ is the single prime of exponent $j$. The three are pairwise
coprime and $Q=1$ is allowed only for $j=5$. Write
$\delta=\alpha r^{j-3}-\beta P\ne0$. We have
$|M-R^3|=M|\delta|/(\alpha r^{j-3})$.

### The fourth exponent

Only $j=4$ occurs among the canonical middle lists. Here $Q=b>L$.
If $|M-R^3|\le G_4$, substitute $P\ge\alpha r(M-G_4)/(\beta M)$
into $Y=P^2 Q^3 r^4$. Then

$$
 (\alpha r)^6 < \frac{Y\beta^2\alpha^4 M^2}{L^3(M-G_4)^2}.
$$

Let $U$ be the floor of the sixth root of the right side. The lower
bound on $|\delta|$ is $s=2$ for $Y,F$ by parity, and $s=1$ for $S$.
In every row $sM>G_4 U$, contradicting the assumed gap.

### The fifth exponent

Suppose $|M-R^3|\le G=G_5$. The previous argument leaves $j=5$.
Set $J=Y\beta^2M^2$. Then

$$
 \frac{J}{\alpha^2(M+G)^2}\le r^9 Q^3\le
 \frac{J}{\alpha^2(M-G)^2}.
$$

Both endpoints lie strictly between the same two consecutive ninth
powers. Thus $Q>1$. For the upper endpoint $E$, set
$h=\lfloor(E/K^6)^{1/9}\rfloor$ and $v=\lfloor(E/K^3)^{1/9}\rfloor$.
Then $r\le v$, and $Q\ge K^2$ implies $r\le h$.

| $M$ | $h$ | $v$ | Strict lower bound on $P/Q$ |
| --- | ---: | ---: | ---: |
| $Y$ | 11492165744157687 | 896664010342505787684 | 585 |
| $F$ | 29058387824162130 | 2267249806569056745134 | 57 |
| $S$ | 5200596842933781 | 405771037868142551766 | 4249 |

To exclude every $r\le h$, we have $0<|\delta|\le G\alpha h^2/M$,
with integer upper bounds 32, 10, 161 respectively. Each signed
difference requires

$$
 \max\left(K,\left\lfloor\sqrt{\frac{M|\delta|-1}{G\alpha}}\right\rfloor\right)
 < r\le h,\qquad
 r^5(\alpha r^2-\delta)^2 Q^3=\beta^2Y.
$$

The subtraction of one includes equality at the original lower bound.
Modulo each test modulus, $Q$ and $r$ are units. Test membership of
$r^5(\alpha r^2-\delta)^2$ in $\beta^2Y$ times the unit cubes.
This works even at primes dividing $\beta$. The moduli 2, 9, 5, 7, 13
leave 7, 1, 8 signed differences respectively. The
[16 intervals](min14_rad3_fifth.csv) have no survivors through 997.

The [C++ sweep](min14_rad3_fifth.cpp) uses 2, 5, 9 and all primes
congruent to 1 modulo 3 through 997. First lift allowed classes
for 2, 9, 5, 7, 13, 19, 31, 37, 43 and one more prime. Let $T$ be
their product. The forward run uses 67 and starts at the multiple
of $T$ at or below the lower endpoint plus the representative.
The reverse run uses 61 and starts from the corresponding translate at
the upper endpoint. The bits step by $T$ or $-T$. The other moduli
through 157 supply ten masks. Clip to the exact interval and test
each remaining value against the larger primes. Both traversals
agree on the intermediate and final counts for every signed difference.

Thus $h<r\le v$ and $K<Q<K^2$, so $Q$ is a single prime.
The last column follows from
$P/Q>\alpha(h+1)^2(M-G)/(\beta M K^2)$. In the middle lists only
235 and 2235 have $j=5$ with a single prime of exponent 3.

## Replay

Run in the experiments directory with Python 3.10 or later, a
64-bit C++17 compiler, GMP and OpenMP. Use the earlier linked notes
for the previous certificates, including the [original factorial
calculation](min14_frontier143.md).

    flags="-std=c++17 -O3 -march=native -fopenmp"
    g++ $flags min14_rad3.cpp -lgmpxx -lgmp -o rad3
    g++ $flags min14_rad3_fifth.cpp -lgmpxx -lgmp -o fifth
    g++ $flags -DRAD3_ALT min14_rad3_fifth.cpp -lgmpxx -lgmp -o fifth_alt
    ./rad3 > cpp.csv
    python3 -S -O min14_rad3.py cpp.csv > py.csv
    ./fifth > fifth1.csv
    ./fifth_alt > fifth2.csv
    python3 -S -O min14_rad3_lists.py cpp.csv py.csv fifth1.csv fifth2.csv
    python3 -S -O min14_rad3_tests.py

The [list checker](min14_rad3_lists.py) alone checks the archives,
integer comparisons, earlier table and signed intervals. It cannot
replace the interval computations. The [controls](min14_rad3_tests.py)
check local conditions, endpoints, the original variables before
clearing denominators, and rejection of incomplete replay files.
