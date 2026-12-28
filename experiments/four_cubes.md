# Four distinct factorials cannot give a cube with $m\ge2$ and $c\le10^8$

Let $2\le m<b<c<d$. If $m!+b!+c!+d!=y^k$ for positive integer $y$
and $k\ge3$, then

$$
(m,b,k)=(2,3,3),\qquad d>c>10^8.
$$

There is **no upper cutoff on the fourth index**. This is an
unconditional computer-assisted result without Lean formalization.
It does not rule out cubes for larger third indices. Squares and
powerful numbers in general are outside this test.

The [four-term bounds](four_bounds.md) give the only remaining
equation $8+c!+d!=y^3$ with $6\le c<d$. Two tests on $c$ alone
will give incompatible upper and lower bounds for $d$.

## A prime above the third index

For each $c$ choose a prime $p>c$, $p\equiv1\bmod3$, for which
$8+c!$ is a noncube modulo $p$. If $d\ge p$, adding $d!$ does not
change this residue. Consequently $d\le p-1$.

For $6\le c\le255$, the [Python check](four_cubes.py) finds such a prime
at most 313 using all cube residues, and checks all 2625 remaining pairs
by exact integer roots. There are no cubes.

For the rest we use Wilson's theorem. Put $j=p-1-c$. Then
$c! j!\equiv(-1)^{j+1}\bmod p$. Since $j!$ is a unit we can test
$(8+c!)(j!)^3$ instead of $8+c!$. For

$$
a=(8j!+(-1)^{j+1})(j!)^2
$$

the test requires $a\not\equiv0\bmod p$ and $a^{(p-1)/3}\not\equiv1\bmod p$.
Every cube fails this test, including zero.

## The forced divisor of $y/2-1$

Write $y=2z$. Then $z^3-1=(c!+d!)/8$ is divisible by $c!/8$.
Let $V$ retain from $c!$ all prime powers for primes $q\not\equiv1\bmod3$.
For each such $q$ dividing $c!/8$, the only cube root of unity modulo
$q$ is 1. It follows that $q\mid z-1$ and $z^2+z+1\equiv3\bmod q$.
For $q=3$ the latter factor is exactly 3 modulo 9. Hence

$$
V/24\mid z-1.
$$

Set $W(c)=\sum_{q\not\equiv1\bmod3}v_q(c!)\lfloor\log_2 q\rfloor$
over primes $q$. As $z>1$ and $V\ge2^{W(c)}$, we have
$z>2^{W(c)-5}$. On the other hand $z^3=(8+c!+d!)/8\le d!$.
With $u=p-1$ and $w(u)=\lfloor\log_2 u\rfloor+1$,

$$
2^{3(W(c)-5)}< z^3 \le u! < 2^{u w(u)}.
$$

Thus a prime as above with **positive** margin $3(W(c)-5)-u w(u)$
excludes every $d>c$, using the two tests together.

## Two complete checks

Both programs cover every $256\le c\le100000000$ and take the first
qualifying prime. They require $1\le p-c\le4096$ and positive margin
at every index. The [output](four_cubes.csv) agrees byte for byte in
all 100 bands. The sum of the prime offsets is 4736758527, their maximum
is 829 and the least margin is **447**.

* The [first program](four_cubes.cpp) sweeps primes increasingly,
  computing $j!$ by products for decreasing $c$. It uses the scaled
  noncube test above. It adds the weight $\lfloor\log_2 q\rfloor$ to
  all multiples of every power of each eligible prime $q$, and sums
  the resulting weights through $c$. Each individual weight is at most
  $\lfloor\log_2 c\rfloor$, so it fits in a byte.
* The [second program](four_cubes_check.cpp) sweeps $c$ increasingly.
  It computes $c!\bmod p$ by directly inverting the product from
  $c+1$ to $p-1$ and checks Wilson's identity before using the
  unscaled cube test. It obtains each weight by repeated division by
  the least prime factor. The stored factors for composites are at most
  $\sqrt{10^8+4096}$.
* Both use 64-bit products for modular arithmetic and totals. The
  [small controls](four_cubes.py) also check the first 100 large cases
  against actual factorials, full prime powers and exact inequalities.

From experiments, with C++17 and Python 3.11+, run

~~~sh
set -eu
g++ -std=c++17 -O3 -march=native four_cubes.cpp -o cubes
g++ -std=c++17 -O3 -march=native four_cubes_check.cpp -o control
./cubes > first.csv
./control > second.csv
python3 -S -O four_cubes.py first.csv second.csv
~~~

The Python file alone verifies the small cases, controls and archive.
Full coverage of $c$ requires the executables. The independent
reduction to the candidate equation is in [four_bounds.md](four_bounds.md).
