# Closing the interval around the fifth power of the radical at 143

Let $Y=(14!+17!+24!+143!)/959920164403200$ and $R=\operatorname{rad}(Y)$.
If $Y$ is powerful then

$$
 |R^5-Y|>11724\cdot10^{215}>10^{219}.
$$

The [previous comparison](min14_radical143.md) allows $R^5\le Y$
only for $Y=p^3q^5r^7$. The new part gives **$|p-r|\ge122$** in
this case, on either side of equality. No list is removed overall.

## Reduction to two close primes

Of the 61 open lists, 59 give $R^5>8418071Y$ by the earlier argument.
For 37, write $Y=p^3 r^7$. Then $R^5/Y=(p/r)^2$ with
$p>183000\cdot10^{18}$ and $r\le181752640278388709727486$.
Both bounds on $R^5$ are sufficient.

For 357 we again have $R^5/Y=(p/r)^2$. Here $p,q,r$ are distinct
primes and $x=\min(p,r)$. By the [long calculation](min14_frontier143.md),
each prime is greater than $K=27\cdot2^{44}$. Hence $K^5 x^{10}<Y$
and $x\le B=8356608381580584$. To exclude $0<|p-r|<122$, take
each signed even difference $d=p-r$ with $2\le |d|\le120$.
Write $p=x+\max(d,0)$ and $r=x+\max(-d,0)$.

For each modulus $m$, take the unit fifth powers $H_m$. All three
primes are units. The two tests

$$
 p/r\in Y^2 H_m,\qquad p^3r^7\in Y H_m
$$

follow respectively from $Y^2=(p/r)(p r^3 q^2)^5$ and
$Y=p^3r^7 q^5$. They are equivalent since $p^3r^7=(p/r)^3r^{10}$
and $Y^6\in YH_m$. No divisor test is needed.

## Certified range

Use 2, 3, 7, 25 and every prime congruent to 1 modulo 5 through 997.
For each $d$ lift the allowed residues of $x$ by adjoining translates,
first modulo 2, 3, 7, 25, 11, 31, 41, 61 and 71. The
[full table](min14_fifth_gap143.csv) has 120 rows. For $|d|$ equal to
50, 62, 82 or 100 a local set is empty, so the row has zero counts.
The other rows have 32702208 initial classes in total.

The forward [C++ run](min14_fifth_gap143.cpp) uses the quotient test
and adds 101 to the initial moduli. The reverse run uses the product
test and adds 131 instead. With $T$ the product including the extra
modulus, each representative $0<s<T$ gives the possible values
$s+jT$ with $0\le j\le\lfloor B/T\rfloor$. The class zero is excluded
by the unit condition at 2. The reverse run uses descending $j$.
The other ten primes through 311 are applied with bit masks.
After clipping to $K<x\le B$ there are 78130 values through 311 and
none through 997. The intermediate counts agree for every $d$.

Consequently the larger of $p,r$ is at least $x+122$. The smaller
of the two possible lower bounds for $|(p/r)^2-1|$ is attained
when the larger prime is the denominator. Thus

$$
 |R^5-Y|\ge Y\left(1-\frac{B^2}{(B+122)^2}\right)>11724\cdot10^{215}.
$$

## Replay

Run in the experiments directory on 64-bit Linux with GMP and OpenMP.

    flags="-std=c++17 -O3 -march=native -fopenmp"
    g++ $flags min14_fifth_gap143.cpp -lgmpxx -lgmp -o gap5
    g++ $flags -DFIFTH_REVERSE min14_fifth_gap143.cpp -lgmpxx -lgmp -o gap5r
    ./gap5 > forward.csv
    ./gap5r > reverse.csv
    python3 -S -O min14_fifth_gap143.py forward.csv reverse.csv

The [checker](min14_fifth_gap143.py) also works without arguments to
check only the archived table, the earlier list bounds, the initial
class counts, empty local sets and all integer comparisons. The two
sweeps and the linked earlier computations establish the interval claims.
