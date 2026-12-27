# Eleven coprime power equations for the fixed d = 143 sum

Let Y be the [reduced sum](min14_factorial143.md). The 106 surviving
exponent lists can be grouped into 11 disjoint types of equations. This
is a change of variables. It does not exclude another 95 lists.

For a row Q below, the equation is

    Y = product over q in Q of A_q^q.

The A_q must be pairwise coprime integers greater than one. Impose these
restrictions on the multiplicity of each prime that occurs in a base.

| Base | Permitted multiplicities |
|---|---|
| A₂ | 1, 2, 3, 4, 5 |
| A₃ | 1, 3 |
| A₅, A₇, A₁₁ | 1 |

The last column gives upper bounds on Ω(A_q), the number of prime
factors **with** multiplicity, in the order specified by Q. They are
coordinatewise maxima over the surviving lists and need not occur at
the same time.

| Q | Lists | Upper bounds on Ω |
|:--|--:|:--|
| 2, 3 | 50 | 6, 4 |
| 2, 5 | 15 | 4, 2 |
| 2, 7 | 5 | 3, 1 |
| 3, 5 | 5 | 3, 2 |
| 3, 7 | 2 | 2, 1 |
| 5, 7 | 1 | 1, 1 |
| 2, 3, 5 | 17 | 4, 3, 2 |
| 2, 3, 7 | 6 | 3, 2, 1 |
| 2, 3, 11 | 1 | 1, 1, 1 |
| 2, 5, 7 | 3 | 2, 1, 1 |
| 3, 5, 7 | 1 | 1, 1, 1 |

In particular, A₇ and A₁₁ whenever present are prime. The 50 lists
in the first row all lead to the same equation Y = A₂² A₃³ with
coprime bases. The triple (2,3,11) forces all three bases to be prime.

## Equivalence and uniqueness

Suppose Y is powerful. By the [factorial and local bounds](min14_factorial143.md)
its exponent list is among the 106. For every prime p with exponent e,
take the smallest prime divisor q of e and put p^(e/q) in A_q.
Distinct bases have no common prime. The maximum exponent in the
list is 11. On the range 2 to 11 the pairs (q,e/q) are precisely
those allowed above, with one pair per exponent. The
[enumeration](min14_groups143.py) checks all 106 assignments and their
inverses and gives the [table](min14_groups143.csv).

Conversely, any solution of a displayed equation with the stated
conditions makes Y powerful because every prime occurs at least twice.
Coprimality places each prime in exactly one base. Since the products
of the permitted pairs cover 2 to 11 without repetition, the assignment
of each prime is forced. Thus if Y is powerful it satisfies exactly
one of the eleven systems.

There were twelve types for the prior 131 lists. The sole missing
type is (2,3,5,7). Its exponents sum to at least 17, contradicting
Y < (2^46)^17 and the lower bound on every prime. Each of the other
eleven rows contains the list Q itself. For that list each exponent
is prime and distinct, so no two entries can go into the same base
with an outer exponent greater than one. This explains why mere
regrouping into coprime powers cannot reduce this set of types further
while covering all surviving lists.

## Additional joint condition

Write W for the product of the bases with odd outer exponent. Since
each such exponent is odd, Y/W is a perfect square. Consequently
W is 3 modulo 8, and W has both negative [Jacobi signs](min14_adjacent143.py)
coming from d = 142. Its squarefree part is the product of the distinct
primes of W because the allowed inner multiplicities are all odd in
those bases. This product exceeds 7 · 10^18. These are joint constraints
on the bases, without assigning a separate negative sign to each one.

## Replay

After the [factorial replay](min14_factorial143.md), run in experiments
with Python 3.11+.

```sh
set -eu
tmp=$(mktemp -d)
python -S -O min14_groups143.py > "$tmp/groups"
diff -u min14_groups143.csv "$tmp/groups"
python -S -O min14_groups143_tests.py
```
