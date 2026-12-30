# Square minima up to one hundred million

For a nonempty finite set of positive indices with minimum $m\le10^8$,
a square sum is possible only for $m=1,4$. No largest-index bound or
term count is assumed. The two minima occur by $1!=1^2$ and
$4!+5!=12^2$. This is a square-specific replay of the idea in
[minimum_windows.md](https://github.com/cndoin/erdos-1108-certs/blob/dbbefd4a009d5260298fbb8bdf5c6a119a88abe5/experiments/minimum_windows.md);
it does not import the larger calculation or use its archives.

Let $R_t=(m+1)\cdots(m+t)$. After division by $m!$, every continuation
has the form $Q+R_t u$, where $Q=1+\sum_{j=1}^{t-1}a_j R_j$ for bits
$a_j$. For any $p\mid m+t$ reduce $R_j$ modulo $p$ to
$\prod_{i=1}^j(i-t)$. This allows a table independent of $m$:
for each $1\le t\le10$ except 2 enumerate all $2^{t-1}$ integer sums
given by this substitution. They are nonzero (for $t>2$ reduce modulo
$t-1$) and at most $3(t-1)!$ in absolute value by the reciprocal
factorial sum. Mark every prime divisor of any such sum. An unmarked
$p\mid m+t$ fixes $v_p(F)=v_p(m!)$ for all continuations. An odd
order excludes a square. All prime divisors of $m+t$ are tested by a
divisor sieve and repeated division. For $t=2$ the formal sum can vanish,
so this screen skips it.

The first pass leaves 540 minima including 1 and 4. For every other
one, try both choices at each position. For $p^s\parallel R_t$,
if $f=v_p(Q)<s$ then $v_p(F)=e+f$ where $e=v_p(m!)$.
Reject odd $e+f$. For $m\le20$ also require the unit
$m!Q/p^{e+f}$ to be a square residue modulo $p$ for odd $p$, or
modulo $2^{\min(3,s-f)}$ for 2. This is necessary since the unknown
remainder after removing $p^{e+f}$ is divisible by $p^{s-f}$.
Surviving $Q$ give both $Q$ and $Q+R_t$ at the next step.
All 538 searches terminate with no possibilities by $t=12$.

Run from this directory with Python, NumPy, Numba:

~~~sh
python -B square_minimum.py > fresh.csv
python -B check_minimum.py
~~~

Compare fresh.csv to square_minimum.csv as text. The checker independently
tests the first decision for the first 20,000 minima using actual products
and every shorter prefix. This finite check covers a sample; the first
command reruns all 100 bands of one million minima. The full scan was
run both with and without Python optimization. No Lean result is claimed.

## Extension to one billion

[minimum_billion.py](minimum_billion.py) applies the same two steps through
$10^9$ using an odd-only divisor sieve. The stored divisors are primes at
most $\lfloor\sqrt{10^9+10}\rfloor$, which fit in 16 bits. Even factors
are removed separately. The first band was compared entry by entry with
the earlier sieve, and all first 100 rows match the earlier ledger.

The [1,000 bands](minimum_billion.csv) left 1,812 possible minima after
the modular screen. Of these, 1 and 4 occur, and all 1,810 other searches
terminate by $t=15$. The same two minima therefore suffice up to $10^9$,
independently of the number or size of later terms. For at most four
terms see the [argument above one billion](../../docs/FOUR_TERM_PRIME_PRODUCT.md).

~~~sh
python -B minimum_billion.py > fresh-billion.csv
diff -u minimum_billion.csv fresh-billion.csv
python -B check_minimum.py
~~~

CI checks the archived billion-range totals and reruns the earlier
hundred-million calculation. The full billion-range command is separate.
