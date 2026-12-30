# Squares of at most four distinct positive factorials through index 100,000,000

> A [later proof](unbounded_last.md) removes the bound on the last index when at most one index exceeds 100,000,000.

**Computer-assisted result for review.** No height conjecture, published
Brocard cutoff, or external finite archive is needed. This computation is
outside Lean. It does not classify sums with five or more terms.

For a nonempty set $S\subseteq[1,10^8]$ of at most four positive indices,
$F(S)=\sum_{s\in S}s!$ is a square exactly in the following cases.

| Terms | $S$ | Positive square root |
|---:|---|---:|
|1|1|1|
|2|1, 4|5|
|2|1, 5|11|
|2|1, 7|71|
|2|4, 5|12|
|3|1, 2, 3|3|
|3|1, 5, 6|29|
|3|4, 5, 7|72|
|4|1, 2, 3, 6|27|
|4|1, 4, 8, 9|635|

## Reduction

Write $N=10^8$. The independent [minimum sieve](square_minimum.md)
leaves only 1 and 4. A sum starting at 4 must use 5 because
$4!$ has order one at 3 and every term from $6!$ on vanishes modulo 9.
The fixed prefix is therefore 144. Use the [one-extra-index result](proof.md)
for any case with at most one index above 32. The other cases starting at
4 are covered by the row $A=144$ in [the two-index calculation](four_terms.md).
This proves the entries with minimum 4, including exclusion of four terms.

For minimum 1, one or two terms are covered by the one-extra-index
result. For three terms with two indices above 32 use the row $A=1$ in
the two-index calculation. For four terms write $1+a!+b!+c!$ with
$2\le a<b<c$. If $a=4,5,7$, use the rows $A=25,121,5041$ when
$b\ge16$, and the one-extra-index result otherwise. The exceptional
pair $(a,b)=(2,3)$ gives $9+c!$, also covered by the one-extra-index
result. This leaves the range below.

## The segmented calculation

[one_large.py](one_large.py) handles $2\le a\le N$, $a\notin\{4,5,7\}$,
$(a,b)\ne(2,3)$, with **no upper limit on either $b$ or $c$**.
It extends [the earlier million calculation](four_terms.md) by storing
only a moving interval of factorials. All witness tests allow residue
zero as a possible square.

1. Find a prime $a<p\le a+1024$ such that $1+a!$ is a quadratic
   nonresidue modulo $p$. This implies $b<p$.
2. For every $a<b<p$, apart from the exceptional pair, find a prime
   $b<q\le b+1024$ such that $1+a!+b!$ is a nonresidue modulo $q$.
   This implies $c<q$.
3. For each $b<c<q$ find a nonresidue witness among the first 48 primes
   above $N+2048$, tabulating all squares modulo these primes.

The two offset limits are checked by exhaustive computation. A missing
witness at any stage stops the program. The first two stages use
Euler's criterion and Wilson's identity
$i!(p-1-i)!\equiv(-1)^{p-i}\pmod p$.
For the second test $q-1-a<2048$ because $b-a<1024$. Thus the last
2048 factorials before each prime suffice, truncated at index zero.
Each table is checked at $(p-1)!$. Prime generation is by the sieve
of Eratosthenes, with extra trial division for the last-stage primes.

The 400 bands of $a$ each cover 250,000 positions and are disjoint.
At the start of a band with lower index $u+1$ the running residues are
$u!$; compute through $(u+250000+2048)!$ and retain $(u+250000)!$
to initialize the next band. At $N$ each stream is verified by Wilson.
The last-stage masks are built from successive odd differences of
squares through $((p-1)/2)^2$. A tested sum is at most $3p-2$ so two
subtractions suffice. Residues are stored as signed 32-bit integers;
products are computed at 64 bits and are below $2^{54}$. Counts are
64-bit. Parallel chunks have separate accounting rows.

|Quantity|Computed result|
|---|---:|
|Eligible $a$|99,999,996|
|Pairs $(a,b)$ including $(2,3)$|3,258,651,881|
|Triples $(a,b,c)$ tested after the pair exception|101,701,413,309|
|Maximum $p-a$|645|
|Maximum $q-b$|689|
|Missing witnesses|0|

The [ledger](one_large.csv) reports the histogram by first successful
last-stage prime. Each row's histogram sums to its number of triples.
Summing $\sum_a(p(a)-a-1)$ for $a=2,\ldots,15$ excluding $4,5,7$
gives 75. Adding this to the earlier independently computed $A=1$
pair count 3,258,651,806 reproduces 3,258,651,881.
The first four bands also match the earlier million program in the
three counts and two maximum offsets. The finite controls alone do not
replace replaying the full code.

## Independent check of the last witness

Only one triple needed a 43rd prime. [last_witness.py](last_witness.py)
finds its band in the ledger, reconstructs the triple, then recomputes
the three factorials modulo each prime by forward multiplication starting
at 1. This last calculation uses no Wilson tables or bitsets. For
$(a,b,c)=(71617649,71617676,71617713)$ the first 42 Euler tests pass.
At $p=100002797$ the sum has residue 22921030 and its Euler power has
residue 100002796, hence it cannot be a square. See the [individual
tests](last_witness.txt). This checks one difficult leaf, not the full
coverage argument.

## Second enumeration

[reverse_bands.py](reverse_bands.py) provides an additional replay. It
constructs a list of possible first indices for each middle index using
a difference array. It then takes the last index in decreasing order.
The offset tests use Jacobi symbols and inverse recurrences. Final
witnesses use 48 different primes above 100005000. A row must match
the original first seven columns, including both upper offsets, and
all final pairs must have witnesses before it is written. The two
methods share the mathematical reduction, Python/Numba environment and
band boundaries. The full [second ledger](reverse_bands.csv) agrees with the original
in all 400 bands, including 101,701,413,309 finite triples. These are
the same triples tested again, not twice as many distinct triples.
A partial output tests only its completed bands.

Run with a new output path; the script uses exclusive creation:

~~~sh
python -B reverse_bands.py --bands 4 --output sample-second.csv
python -B reverse_bands.py --output full-second.csv
diff -u reverse_bands.csv full-second.csv
python -B compare_ledgers.py
~~~

## Reproduction

Use Python 3.11+ with NumPy and Numba in this directory. Use a shell
that writes plain UTF-8 text. For the segmented part:

~~~sh
python -B one_large.py > fresh.csv
python -B check_bands.py fresh.csv
diff -u one_large.csv fresh.csv
python -B last_witness.py
~~~

A short check uses the option --bands 4 on both Python commands and
compares against the first five lines including the header. It covers
only the first million. See [the directory guide](README.md) for all
other components.

## Limits

For an unrestricted last index this computation rules out every
nonexceptional branch above. It leaves the shifted square tails and
the branches with multiple large indices in [the earlier reduction](four_terms.md),
now with $a\le10^8$ in place of $a\le10^6$ for the nonexceptional
minimum-1 range. No inference of global finiteness is made.
