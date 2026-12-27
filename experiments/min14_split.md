# Minimum 14, the case d = 149 and a sharper bound for all 17 residuals

The [subsequent witness](min14_d142.py) excludes 142 unconditionally. The following analysis uses the original 17 indices.

**Unconditional result.** For every d on the [17-index list](README-min14.md),
the squarefree part of R exceeds 10^16. This improves the previous 10^13
bound by a factor of 1,000. None of the 17 sums is declared non-powerful
by this bound alone.

**Conditional result.** A powerful solution at d = 149 would violate
Baker's explicit abc inequality for its normalized triple. Together with
the earlier ten contradictions, this leaves 89, 117, 129, 132, 142 and 143
under that hypothesis. The earlier [seven-case report](min14_abc.md)
is retained as a historical calculation.

## 1. Square classes without abc

Put D = 959920164403200, C = 646354171, T = d!/D and R = T+C.
The original sum equals D times R. D is powerful and coprime to R, as
verified in the [previous reduction](min14_abc.md). Write R = b u² with
b squarefree, i.e. b is the product of primes occurring to odd exponent.
This decomposition exists for any positive R.

For these 17 indices R is 3 modulo 8 and is a unit at every odd prime
p ≤ 599. Thus b is 3 modulo 8 and belongs to R times the nonzero squares
modulo p. Through p = 89 all R agree with C modulo p. From p = 97
onward use the individual residues. It suffices to search all integers
1 ≤ z ≤ 10^16 satisfying these necessary conditions, even without
requiring squarefreeness or divisibility.

The first checker constructs classes modulo 8 times all odd primes
through 29, extends them by 31 and 37, and obtains 538,876,800 classes
modulo 29,682,952,539,240. Each class represents v + j times the period
with 0 < v < period and j ≥ 0. Bit j in each mask tests exactly that
offset. Padding is discarded by the inclusive upper bound. For each
new prime, all lifts are examined, so induction from 3 modulo 8 proves
coverage. The second checker uses a different period (through 31),
reverse CRT lifts, Euler's criterion and a bit for each index. It computes
the later residues directly by modular factorials.

Both give **36,225,125** integers after the shared tests through 89 and
**zero** survivors through 599 for any of the 17 indices. No cube
divisibility assumption enters the two programs. The result concerns
the squarefree part, not the size of every prime divisor.

## 2. What follows for 149 without abc

Assume R powerful and write k for the number of distinct prime factors.
Every prime divisor exceeds 10^9 by the [roughness check](min14_rough.cpp).
All exponents are at least two, and every odd exponent is at least three.
There are two exhaustive possibilities.

1. Exactly one odd exponent. Its prime equals b and exceeds 10^16.
   Hence R > 10^(48 + 18(k−1)) = 10^(18k+30).
2. At least two odd exponents. Then b > 10^18 and R > 10^(18k+18).

At d = 149, 10^245 < R < 10^246. The first case forces k ≤ 11,
the second k ≤ 12. If k = 12 then the exponent sum is at most 27,
since all primes exceed 10^9. Starting from twelve twos leaves at
most three increments, with at least two odd exponents required.
Only ten twos and two threes, or nine twos and three threes, remain.

The [pattern table](min14_patterns.csv) compares the same size, gcd and
parity tests at the old and new thresholds. If e is the unique odd
exponent and the exponent sum is s, require 10^(9s+(t−9)e) < R for
threshold 10^t. With more than one odd exponent require 10^(9s) < R.
The gcd must equal one by the exact non-power check. Counts refer to
sorted exponent multisets, **not distinct sums**. For d = 149 the counts
are 2,138 and 1,972, a difference of 166. Dynamic programming and direct
partition enumeration agree. No surviving multiset is asserted realizable.

## 3. Separate conditional argument

Only here assume [Baker's explicit abc inequality, Conjecture 1.2](https://www.impan.pl/shop/publication/transaction/download/product/82793?download.pdf=)
for T + C = R. With E = R/rad(R)², one has E ≥ b under powerfulness.
Use the two cases independently in the [integer comparison](min14_abc.md).
Let W bound the number of primes in TCR, and M bound rad(TCR).
For each case take W = pi(d)+2+(the corresponding cap on k).
With L the lower bound on E, take M = C times the product of primes
through d times floor(sqrt(R/L)). The table gives the d = 149 checks.

| Odd exponents | L | k at most | W used | Contradiction |
|---|---:|---:|---:|---|
| One | 10^16 | 11 | 48 | Yes |
| Two or more | 10^18 | 12 | 49 | Yes |

Both satisfy 5 R W! 1000^W > 6 M H^W, H = 694 bit_length(M). The
independent calculation verifies every possible prime count with a
different log bound. These are strict integer comparisons. They prove
incompatibility with the explicit conjecture, not an unconditional
exclusion. In the [full table](min14_split.csv), 1 denotes a verified
conditional contradiction and 0 denotes an inconclusive test.

## Replay

Run from experiments on 64-bit Linux with GCC, OpenMP, GMP, Python 3.11+
and python-flint 0.9.0. The Python calculations rely on the successful
sieve runs immediately above them. See the previous report for details.

```sh
set -e
g++ -std=c++17 -O3 min14_rough.cpp -lgmpxx -lgmp -o /tmp/m14-rough
/tmp/m14-rough
g++ -std=c++17 -O3 -march=native -fopenmp min14_classes.cpp -lgmpxx -lgmp -o /tmp/m14-classes
g++ -std=c++17 -O3 -march=native -fopenmp min14_recheck.cpp -o /tmp/m14-recheck
OMP_NUM_THREADS=3 /tmp/m14-classes
OMP_NUM_THREADS=3 /tmp/m14-recheck
python -O min14_split.py > /tmp/m14-split.csv
diff -u min14_split.csv /tmp/m14-split.csv
python -O min14_patterns.py > /tmp/m14-patterns.csv
diff -u min14_patterns.csv /tmp/m14-patterns.csv
```

The two sieves and both comparison procedures are computational
certificates, not Lean proofs.
