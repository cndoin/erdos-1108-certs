# The adjacent indices 142 and 143: joint power classes

**Unconditional update.** A separate [prime certificate](min14_d142.py)
now excludes d=142 in full. This document preserves the joint calculation
before that step. All 404 surviving patterns for 142 are superseded by
the prime certificate. The 410 for 143 are the input to
the [subsequent d=143 reduction](min14_live143.md), leaving 191.
No abc assumption is used.
Let D = 959920164403200, C = 646354171 and R(d) = C + d!/D. The original
sum is D R(d). The [earlier certificate](min14_pair.md) verifies that
D is powerful and coprime to both residuals, both are below 10^233, and
every prime of either residual exceeds 40 billion. It also supplies the
starting lists of possible exponent multisets. This update strengthens
the size restrictions on those lists.

| d | Previous | Removed here | Still possible by these tests |
|---:|---:|---:|---:|
| 142 | 453 | 49 | 404 |
| 143 | 456 | 46 | 410 |

[Full 909-row audit](min14_joint_patterns.csv). Each lower bound is the
integer coefficient times 10 raised to power_of_ten. The actual R must
strictly exceed this product. A pass means only that this size test is
inconclusive. The exponents describe the prime factorization of R, not
that of D R. The previous cap of nine distinct primes is unchanged.
All three nine-prime patterns still pass for both indices.

## Shared congruences and their limitation

Write X = R(142), Y = R(143). Direct evaluation gives gcd(X,Y)=1 and

    Y = 143 X − 142 C.

Both agree with C modulo every odd prime up to 139, and are 3 modulo 8.
The programs check the relevant common residues and keep the two indices
separate for later primes. The shared search accelerates both individual
tests. No test presupposes that the other sum is powerful.

There is an obstacle to stronger conclusions from unit congruences alone.
Fix any positive modulus M coprime to XY. For any surviving exponent
multiset e, gcd(e)=1. Choose signed integers c_i with sum c_i e_i = 1.
Then the units x_i = X^(c_i) modulo M satisfy product x_i^(e_i) = X
modulo M. The same construction independently represents Y using any
surviving multiset for Y. The affine relation holds automatically.
This proves simultaneous solvability with **unrestricted units** for
every pairing, even if M combines many such moduli. It says nothing about
realizing these units by distinct primes in the available size range.

The [unit check](min14_joint_units.py) instantiates this lemma with M
the fourth power of the product of primes through 1200. It verifies each
of the 404 and 410 representations, hence all 165640 pairings by
independence. The count is not a count of integer solutions. In particular, the
new witness for d=142 is a nonunit modulus for X, so it falls outside
the scope of this observation.

## What the size tests add

1. Write R = b u² with b squarefree. Then b is 3 modulo 8 and belongs
   to R times the nonzero square classes modulo every odd prime through
   599. As in the [square-class proof](min14_split.md), enumerate all
   integers up to and including 10^18, without requiring squarefreeness.
   There are 3623111910 survivors through 89, then 3245965 through 139,
   then no survivor for either index through 599. Therefore b > 10^18.
   If just one exponent is odd its prime must exceed this threshold.
   The mask check verifies lift sets, every progression mask bit, and
   the individual final filters using modular factorials.
2. Suppose all exponents except one are divisible by q. If the exception
   is e modulo q, then R = z^e u^q where z is the exceptional prime.
   We use only gcd(e,q)=1. For every unit modulus tested, z must lie
   in R^t times the subgroup of q-th powers, with e t = 1 modulo q.
   Indeed R^t/z is a q-th power. The alternative check uses
   z^(e h) = R^h modulo m, h = phi(m)/gcd(phi(m),q). This follows
   directly by Euler's theorem and also works for q=9.
3. For each prime in a pattern take the **maximum** of its applicable
   lower bounds, then multiply the powers of these bounds across
   distinct primes. The second implementation detects the exceptional
   exponent by testing divisibility of the gcd of all other exponents.

For example, R = p^4 r^9 would force p > 10^18 by q=9, e=4 and
r > 10^18 by the square test. Thus R > 10^234, impossible for either
index. Similarly R = p^5 r^11 would force p > 10^13 and r > 10^16,
so R > 10^241. The pattern (2,3), on the other hand, survives.

## Higher power search

The [41 rows](min14_joint.csv) are exhaustive over odd integers z from 1
to the listed inclusive bound for their individual (q,e) tests. For
prime q use q². For q=9 use 27. In addition use every odd prime p ≤ 1200
with gcd(p−1,q)>1. All moduli used are checked to be units for both R.
The basic bounds are 10^16 for q=3,5, 10^15 for q=7, and 10^13 for
q=11,13. The enhanced rows are 10^17 for (5,4) and (7,5), and 10^18
for (9,4).

Begin with odd z and lift through pairwise coprime common moduli,
including all admissible lifts at each step. For a base v and period T,
bit j corresponds to v+jT. For each of nine further moduli a bit is
kept if **either** index allows it. These word masks repeat after m
whole words since a shift of 64m offsets is zero modulo m. The scalar
check discards padding above the inclusive limit and intersects the
two-index masks across every remaining modulus, including the nine.
This last intersection requires one consistent index. Both residue
construction methods and opposite lifting orders agree on all counts.
They share the final progression traversal.

## Reproduction

Run the [previous pair reduction](min14_pair.md) for its starting data.
Run below in experiments on 64-bit Linux with GCC, OpenMP, GMP and
Python 3.11+ with python-flint 0.9.0. The two main scans may take minutes.
The Python audit consumes the bounds certified by the C++ runs.

```sh
set -eu
tmp=$(mktemp -d)
export OMP_NUM_THREADS=4
for n in min14_pair_square18 min14_pair_mask_check min14_joint; do
  g++ -O3 -std=c++17 -march=native -fopenmp "$n.cpp" -lgmpxx -lgmp -o "$tmp/$n"
done
"$tmp/min14_pair_mask_check"
"$tmp/min14_pair_square18"
"$tmp/min14_joint" > "$tmp/one"
"$tmp/min14_joint" --euler > "$tmp/two"
diff -u min14_joint.csv "$tmp/one"
diff -u "$tmp/one" "$tmp/two"
python -O min14_joint.py > "$tmp/results"
diff -u min14_joint_patterns.csv "$tmp/results"
python -O min14_joint_check.py
python -O min14_joint_tests.py
python -O min14_joint_units.py
```

This is a computational certificate. It has not been formalized in Lean.
