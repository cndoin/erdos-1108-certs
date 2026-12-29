# A linear row bound for a unique minimum

The [polynomial avoidance proof](SPARSE_GAPS.md#2-avoidance-for-fixed-polynomials) separated every pair among $M$ monomials using up to $\binom M2$ Legendre rows. For **nonvanishing alone**, all the conclusions there requiring only nonvanishing hold with
$$
                               D=M-1 .
$$
In particular this improves the term threshold in (2) and the exponent in the coefficient bound (4). We prove this stronger row estimate without a height hypothesis. The application to a union of gaps continues to use the external higher abc input. Since its exception has an unspecified number of monomials, the all-gaps result still uses a little-oh term bound.

## 1. A simultaneous minimum lemma

Let $A_1,\ldots,A_l$ be nonempty finite sets of real vectors in dimension $d$. There exist **nonnegative integer** weights $n_1,\ldots,n_d$ such that
$$
         \sum_i n_i\le\sum_{j=1}^l(|A_j|-1)
$$
and $x\mapsto n\cdot x$ has a unique minimum on each $A_j$ simultaneously. Repeated sets in the list are allowed.

Induct on $d$. Dimension zero is immediate. Partition each $A_j$ into $r_j$ classes according to the last coordinate $a$, keeping separate classes belonging to different sets. Drop the last coordinate within each class. This is injective there. The inductive hypothesis supplies a common vector of weights $n'$ at total cost at most $\sum_j(|A_j|-r_j)$ that isolates a minimum in each class.

For set $j$ let $b_a$ be the minimum value of $n'\cdot x'$ in the class with last coordinate $a$. At last weight $t$ the candidate minimum from that class is $at+b_a$. Among $r_j$ lines with distinct slopes, at most $r_j-1$ real values of $t$ give a tie at the minimum. At each tie charge one of the steeper minimizing lines. At all later values that line is strictly above a shallower line from the tie, so it can never be charged again. A line with the smallest slope is never charged.

Thus the union of forbidden last weights has size at most $\sum_j(r_j-1)$. Choose an integer from zero to this bound inclusive outside the union. Adding the costs proves the lemma. The bound is sharp for one set of $d$ standard basis vectors, since at most one coordinate can have weight zero in an isolating vector.

## 2. Applying the lemma to monomials

Fix a homogeneous polynomial with $M\ge2$ nonzero monomials. Carry out the scale and row selection in [Section 2 of the sparse gap proof](SPARSE_GAPS.md#choosing-the-row-directions) with $D=M-1$. Partition the exponent vectors $\gamma$ into classes modulo the subgroup $L_1$. Equivalently two monomials belong to a common class when the difference $u$ has $|u\cdot a|/X\to0$.

Replace each exponent vector by
$$
                      (\gamma\cdot c^{(i)})_{1\le i\le s}.
$$
This is injective on the support, since the correction vectors span the space with zeroth coordinate zero and the exponent vectors have fixed total degree. Apply the lemma to the separate classes. If there are $l$ classes the total number of rows used is at most $M-l\le M-1$.

Realize each weight $n_i$ by that many copies of the $i$-th target, and fill unused rows near zero as before. For primes outside the prefix exceptions and coefficient support, the difference in orders between monomials in the same class is exactly the difference of their weighted values. Hence each class has just one monomial of minimum order. Two monomials from different classes have order difference tending to infinity in absolute value by the large-form estimate, uniformly over primes in the specified neighborhoods. There is therefore one global minimum. This proves nonvanishing, including for the prefix variant, and the same log weight of available primes proves (4) with $D=M-1$.

For comparison, take four monomials and block minima separated by $N^{1-o(1)}$. The allowable coefficient on $\log N/\log\log N$ for a nonvanishing test can now be any number strictly below $1/3$. The earlier pairwise separation guarantees all orders distinct for coefficients strictly below $1/6$.

## 3. Verification scope

[TieBudget.lean](../spectral/TieBudget.lean) verifies that a steeper line loses permanently and that the number of tied integer arguments for one group is at most the number of lines minus one, given witnesses at each tie. [RowAvoidance.lean](../spectral/RowAvoidance.lean) checks noncancellation at a unique minimum. The induction, prime selection and application to the exceptional polynomial remain on paper.

Run `python -B -S -O experiments/tie_budget_controls.py` for 19 basis tests attaining equality, every nonempty subset of two small grids (766 tests) and 800 deterministic trials on lists covering 2,406 sets. The code checks uniqueness in every class and checks that a charged line never returns at a later tie.
