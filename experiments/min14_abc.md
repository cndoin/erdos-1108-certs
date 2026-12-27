# Minimum 14 under Baker's explicit abc inequality

**Conditional conclusion.** Of the 17 indices recorded at acd882b, the ten
listed below cannot yield powerful sums **if** Baker's explicit inequality
holds for their indicated triples. Equivalently, a powerful sum at any of
these ten indices would supply a counterexample to that inequality.

    172 173 181 185 200 210 230 232 261 272

This leaves seven possibilities under that hypothesis. No conditional
exclusion is removed from the unconditional witness list. The argument
does not use the ordinary asymptotic abc conjecture as a substitute for an
explicit bound.

## Unconditional inputs

Use the [kernel notation and certificate](min14_kernel_notes.md). Write
T = d!/D, R = T + C, with C = 646354171 = 283 · 2283937, the product of
two primes. The programs check integrality, gcd(T,C) = gcd(R,D) = 1 and
the constant factorization. Thus (T,C,R) is a coprime abc triple.
The original sum is powerful exactly when R is powerful.

For all 17 values, a segmented sieve and exact gcd checks give

    gcd(product of R, product of primes through 10^9) = 1.

This checks 50,847,534 primes, including the possibility of repeated
divisors. Each R is also not a perfect power by integer root tests, checked
separately with FLINT. In particular a powerful R needs at least two
distinct prime factors.

Let rad denote the product of distinct prime divisors and let omega count
them. If R is powerful, set E = R/rad(R)^2. Write R = a²b³ with b
squarefree. Prime by prime, E/b is an integer square, since e−2 is
nonnegative and has the parity of e for each exponent e≥2. Thus the
previous computation gives E ≥ b > 10^13.

## Exact comparison

The hypothesis is Conjecture 1.2 in S. Laishram and T. N. Shorey,
[Baker's explicit abc-conjecture and applications](https://www.isid.ac.in/~shanta/PAPERS/ABCExplicitI.pdf),
page 1. With N = rad(TCR) and w = omega(TCR) it reads

    R < (6/5) N (ln N)^w / w!.

Suppose E ≥ L, initially L = 10^13. Then rad(R) ≤ U = floor(sqrt(R/L)).
As each prime of R exceeds B = 10^9, omega(R) ≤ m, where m is the
largest integer with B^m ≤ U. Let P be the product of the primes through
d. All prime divisors of T are at most d, so

    N ≤ M = P C U,       w ≤ W = pi(d) + 2 + m.

Here pi counts primes. Take H = 694 · bit_length(M). Since ln(2) < 0.694
(by a degree-six exponential lower sum), ln N < H/1000. The verifier checks
H ≥ 1000 W, making (H/1000)^w / w! nondecreasing up to W. A sufficient
contradiction is therefore the following integer comparison.

    5 R W! 1000^W > 6 M H^W

It succeeds on the ten rows above. An independent checker bounds the log
using exp(1)>2.718, squares the inequality to avoid a square root, and
tests each possible w separately.

## Necessary conditions on the other seven, still assuming Baker

The [CSV](min14_abc.csv) records the maximum counts under powerfulness,
the conditional exclusions, and for the other rows the following bounds.
To prove a lower bound k on omega(R), test the same contradiction with
m capped at k−1, or use the unconditional non-power check for k=2. To
prove E < 10^y, rerun with L = 10^y. These bounds are sufficient, with
no optimality claim.

| d | Possible omega(R) | Strict upper bound on E |
|---:|---:|---:|
| 89 | 2–6 | 10^38 |
| 117 | 2–9 | 10^34 |
| 129 | 4–10 | 10^23 |
| 132 | 3–10 | 10^26 |
| 142 | 6–12 | 10^22 |
| 143 | 7–12 | 10^21 |
| 149 | 10–12 | 10^18 |

For the last five rows any exponent ≥4 would give E ≥ b p² > 10^31.
Thus every exponent must be 2 or 3. At d=149 there must be exactly one
cubed prime, since two would give b > 10^18, and no cubed prime would
give b=1. That prime lies strictly between 10^13 and 10^18. All the
other 9 to 11 primes would have exponent two.

## Replay

Run in the experiments directory with Python 3.11+, python-flint 0.9.0
and a C++17 compiler with GMP. Each step is required for this replay.
The external flag relies on the preceding successful sieve. The CSV
checker independently verifies the arithmetic implications given those
inputs. No Lean formalization is claimed.

```sh
set -e
python -O min14_kernel.py
g++ -std=c++17 -O3 min14_rough.cpp -lgmpxx -lgmp -o /tmp/min14-rough
/tmp/min14-rough
python -O min14_abc.py --external-rough > /tmp/min14-replay.csv
diff -u min14_abc.csv /tmp/min14-replay.csv
python -O min14_abc_check.py
python -O min14_abc_negative.py
```
