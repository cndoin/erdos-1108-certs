# Least indices of perfect powers among sums of distinct factorials

Let S be any nonempty finite set of **positive** integers. Write
m = min S and F = ∑_{i in S} i!. No bound is imposed on max S or |S|.

**Computer-assisted theorem.** Among 1 ≤ m ≤ 10^9, the possible
least indices for F = y^k with integers y ≥ 1 and k ≥ 2 are exactly
**1, 2 and 4**. They occur since

    1! + 2! + 3! = 3²,    2! + 3! = 2³,    4! + 5! = 12².

In the same range the order-one part of the computation rules out
**352409613** least indices for powerful values, with any finite suffix.
The other perfect-power exclusions can use several positive orders with
gcd 1. Such a gcd on its own does not rule out powerful values.
Neither result implies finiteness in Erdős #1108. For example the
minimum 1 still permits the entire family 1! + n!.

The [exponent check](minimum_exponents.md) further shows that at 2
the exponent must be an odd prime at most 251, and at 4 it must be 2.
Consequently a composite exponent forces minimum 1 within this range.

## Asymptotic results

The same window gives two arguments with no computational cutoff.

* [Perfect powers](minimum_powers.md). The set of possible least
  indices has density zero, even taking the union over all exponents.
* [Powerful values](minimum_powerful.md). The excluded least indices
  have lower density greater than 0.2109. For each sufficiently large m,
  at most 2^(0.89m) initial strings on [m,2m) can extend to a powerful sum.

See [finite controls](minimum_density_tests.py) for checks on the
constants, window identities and Fourier phases. Run
`python3 -S -O minimum_density_tests.py` in experiments. The asymptotic
proofs are mathematical arguments for review, independent of the finite
sieve and these controls.

## The window before a multiple of p

Let p be prime and let 1 ≤ t < p with p dividing m+t. Write a_j for
the bit selecting (m+j)!, so a_0 = 1. After dividing F by m!, all
terms from position m+t onwards vanish modulo p. Thus

    F/m! ≡ D_t(a) = 1 + ∑_{1≤j<t} a_j ∏_{i=1}^j (i−t)     (mod p).

These integers are independent of m and p. When t ≥ 3 they are 1
modulo t−1, hence nonzero. Also D_1 = 1. Skip t = 2 since the word
with a_1 = 1 gives zero. If p divides none of these finitely many
integers for a given t, the exact order of F at p is

    V_p(m) = v_p(m!) = ∑_{i≥1} floor(m/p^i).

This works simultaneously for every choice of the prefix and tail.
For t = 1 this just says that the order at every prime dividing m+1
is fixed. For example, every sum of minimum 14 has orders 5 and 2
at 3 and 5, so it can never be a perfect power.

## Finite computation

The [first pass](minimum_windows.cpp) tabulates forbidden primes from
all D_t through t = 16. Their absolute values are at most
3·15! < 2000000² by the sum of the reciprocal factorials. Trial
division suffices. The program uses signed 64-bit arithmetic for the
words and stores prime divisors only up to the target limit.

1. For m = 2p−t, test t through 16 as above. A successful test
   gives V_p(m) = 1. These 352409613 minima cannot yield powerful F.
2. At every other m use t through 10 and the eligible primes dividing
   m+t up to m. A perfect-power exponent would divide every fixed
   order, hence their gcd. This excludes another 647588773 minima.
   Use gcd 0 for the empty collection.
3. For the [1614 remaining minima](minimum_left.csv), keep both
   choices of each new bit unless ruled out as described below.
   This removes 1611 minima and leaves precisely the three examples.

The [block table](minimum_windows.csv) partitions 1 through 10^9
into 1000 consecutive inclusive intervals. Its counts are disjoint
in the order above. The second column of the residual file is the
gcd from step 2. Step 3 recomputes all constraints from scratch.

The first pass uses segmented sieves for h = m+t. For composite h
remove the full power of the smallest prime divisor, then look up
factors of the odd cofactor, which is at most (10^9+10)/2. A prime h
itself is above m. All composite sieve arguments are at most 10^9+16,
so the smallest prime fits in 16 bits.

A [second full pass](minimum_windows_check.cpp) builds the window
integers by reverse evaluation. It starts from primes, visits their
multiples jp, and applies

    V_p(jp−t) = j−1 + V_p(j−1)      for 1 ≤ t < p.

Here V_p(j−1) means the order in (j−1)!. The j = 2 pass precedes
the passes with j ≥ 3. For t ≤ 10 all forbidden primes are below
2000000 since 3·9! < 2000000. Both complete outputs agreed byte
for byte, including all 1614 gcd entries.

## Resolving the remaining prefixes

After h bits put R = (m+h)!/m! and let q be the sum of the selected
terms divided by m!. Every continuation is m!(q+zR) for some
nonnegative integer z. If f = v_p(q) < v_p(R), then v_p(F) is
exactly e = V_p(m)+f and F/p^e is congruent to m!q/p^e modulo p.

The [branching check](minimum_windows.py) uses the gcd of these e.
If it is 1 no continuation is possible. At m ≤ 24 and gcd g ≥ 2
also try each prime k dividing g. A necessary condition for this k is

    (m!q/p^e)^((p−1)/gcd(k,p−1)) ≡ 1  (mod p)

at every fixed order, including zero. Indeed the unit would be a
k-th power. It suffices to consider prime k by taking any prime
divisor of a putative exponent. The check always retains a branch
if all observed orders are zero. No rejection uses a depth cap.

All 1611 exclusions finished by h = 15. The [second check](minimum_windows_tests.py)
enumerates every binary word of each minimum's closing length,
including words pruned earlier in the first pass. It obtains the
relevant primes as the divisors of R/gcd(R,q), uses the base-p digit
formula for the factorial order, and enumerates the unit powers
directly in the small cases. It checks **243525** leaves.

## A short derivation of the minimum-14 prefix

For a powerful F with m = 14 both 11² and 13² must divide F.
Indices at least 26 do not affect either congruence. Testing the
2048 possible initial subsets through 25 leaves 20. Only two of
these have at most four members.

| Initial subset | p | Sum modulo p² | Consequence |
| --- | ---: | ---: | --- |
| 14, 17, 24 | 283 | 100·283 | A later index below 566 is necessary |
| 14, 19, 23, 24 | 79 | 26·79 | A later index below 158 is necessary |

In particular any powerful four-term value must have the first
prefix, with fourth index between 26 and 565. See the
[four-term study](README-min14.md) for the further reduction.
These tests do not decide (14,17,24,143).

## Replay

Run from experiments with a C++17 compiler, OpenMP and Python 3.11+.
Keep standard error separate for the two residual tables.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=8
for src in minimum_windows minimum_windows_check
do
  g++ -std=c++17 -O3 -fopenmp "$src.cpp" -o "$tmp/$src"
  "$tmp/$src" > "$tmp/$src.rows" 2> "$tmp/$src.left"
  python3 -S -O minimum_windows.py "$tmp/$src.rows" "$tmp/$src.left"
done
python3 -S -O minimum_windows_tests.py
```

Running the Python checker alone checks the archives and resolves
the listed residual minima. Reproducing coverage requires the C++
sieve. This is an exact computation outside Lean.
