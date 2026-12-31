# Four-term powerful sums with minimum index 14

[中文本地运行指南](../LOCAL-143.zh-CN.md) · [Local launcher](../run143.py)

From the repository root, `python run143.py check` verifies the archived
factorials and unit products through 192H, both cubic sieve archives,
the fifth-power test, the square-class extension and the current order
table. It then exports the original 50 cases. The guide separates archive checks
from the C++ replays. For the [192H factorial replay](min14_exact143.md#reproduction)
see the individual replay instructions. In experiments run
`python3 -SO min14_weight143_tests.py` for the independent product and
order checks.

For strictly increasing positive indices (14,b,c,d), any powerful sum must
have (b,c)=(17,24) and d in the following **unresolved** list.

89, 117, 129, 132, 143, 149, 172, 173, 181, 185, 200, 210, 230, 232, 261, 272

There are 16 such candidates. None is claimed to be powerful.
The [four-term minimum theorem](minimum_four.md) shows that the same
list covers **all** powerful sums of at most four distinct positive-index
factorials whose minimum exceeds 10. No upper bound on any index is
assumed. These are computer-assisted arguments without a Lean proof.

The [fourth-index bounds](four_bounds.md) give **finiteness for all
minima at least 5** with at most four terms, using the earlier 217
triple certificates. The same note classifies perfect powers of
exponent at least 4 with at most four terms and minimum at least 2.
With exactly four terms and minimum at least 2, a power of exponent
at least 3 must be a cube of the form 8 + c! + d! with
[d > c > 10^8](four_cubes.md). The fourth index is unrestricted.

## Arbitrary later terms

For every minimum m at least 18, a powerful sum must use at least five
indices in [m,2m), regardless of the suffix. See the
[prime intervals and range checks](minimum_four.md).

The [least-index certificate](minimum_windows.md) gives a separate
result for any number of terms. With minimum index at most 10^9, a
perfect power must start at 1, 2 or 4. For minimum 14 the orders at
3 and 5 alone rule out every perfect power. Only 20 initial subsets
of indices 14 through 25 pass the powerfulness tests at 11 and 13.
The sparse cases recover the prefix (14,17,24) for four terms.
They leave the powerfulness question at d = 143 open.

See also the [exponent restriction at 2 and 4](minimum_exponents.md)
and the asymptotic arguments for [perfect powers](minimum_powers.md)
and [powerful values](minimum_powerful.md).

## Current direct result for d = 142

The [standard-library certificate](min14_d142.py) proves the following
without any abc assumption. Put S = 14! + 17! + 24! + 142! and
p = 7483347383785540447494971. Then

    S mod p² = 38495442085381668902995181397125805924512670856187
             = p × 5144147413066943686764097.

The multiplier lies strictly between 0 and p. Thus v_p(S)=1, excluding
the entire d=142 candidate. The prime is certified by a recursive
Lucas order proof, with direct trial division below 1000. The checker
recomputes the sum exactly and by independent modular recurrences.
The witness table was also verified with FLINT and PARI. This does
not rely on any exponent-pattern counts.

## Current unconditional restrictions for d = 143

Write S = 14! + 17! + 24! + 143!. If S = P Q with P and Q
nontrivial perfect powers, then one is a square, the other a cube,
and **|P − Q| > 10^104**. There are zero, two or four unordered pairs.
For P = U² and Q = V³, the [full-sum base gap](min14_liftgap143.md)
gives **|U − V| > 10^32** with no ratio hypothesis. For each of
the two small-prime assignments, a separate conditional comparison
at the fifth power of rad(Y) leaves twelve orders in six canonical
lists. These restrictions do not change the global counts.
The [full-sum argument](min14_sum143.md) also treats pairwise
coprime products and the two contributions after removing 2^11 and
3^5. A factor ratio between 2/3 and 3/2 permits 29 canonical prime
orders for the product after removal, or 54 for S itself. No such
ratio is assumed in general.

Put Y = S/959920164403200 and H = 2^44. The
[unit products](min14_weight143_units.csv) and
[exact factorial at 192H](min14_exact143_factorials.csv) prove that **every prime
dividing Y exceeds 3377699720527872 = 192H**. Already at 186H the
bound implies **Ω(Y) ≤ 14**, so its largest prime exceeds
41167198360928285, unconditionally. The [two inequalities](min14_weight143.md)
exclude eight more exponent lists, including **222333, 23334 and 3334**
from the original 50 coprime square-cube lists. The [completed square-base scan](min14_fourcube143.md)
excludes **23333, 2336 and 239**.
The [fifth-power test](min14_odd143.md) gives **a > 24 · 10^18**
in every Y = a³ b⁵. Outside the original 50 this removes two orders
for the list (3,5,5), leaving only 553 in increasing prime order.
The [square-class extension](min14_square4731.md) gives **b > 4731 · 10^18**
for Y = b t². It excludes 22225, 2245 and 256 and removes eight orders
in the original 50 lists. The [current table](min14_square4731_orders.csv)
leaves **24 of 50 with 144 orders** and **46 lists in seven families
with 285 orders overall**. The tuple (14,17,24,143) remains unresolved.

For the coprime family the [suffix derivation](min14_suffix143.md)
gave 152 orders at 1400 units. The [independent comparison](min14_square4731_tests.py)
repeats it with the new bound. Two distinct representations Y = x² y³
now force the coprime family, with list 236, 238 or 2236.

In every Y = x² y³ the cube base y is cube-free with at most three
prime factors counted with multiplicity, and x > 135000 · 10^18.
When Ω(Y) is even, any such representation is unique and y is a
product of two distinct primes. When there are two representations,
exactly one cube base is prime. If Y is powerful, no prime exponent
exceeds eight.

If Y = a³ b⁴ then a and b are squarefree with at most two prime
factors each. If Y = x² y³ and Ω(y) ≥ 3 then x is prime or the product
of two distinct primes. These conclusions allow common factors.
Powerfulness would imply rad(Y)^5 > 8447037 Y.

The
[completed cubic sieve](min14_cubetail143.md) proves z > 182126 · 10^18
whenever Y = z u³. Together with the seventh-power bound this excludes
**Y = a³ b⁷**, even for bases sharing primes. Every Y = a³ b⁴ has a < b².
The orders 73 and 433 are excluded, removing the list (3,7).
For (3,3,4) the remaining orders are 334 and 343.

### Earlier prime bounds and order counts for d = 143

The [cubic table](min14_cubetail143_orders.csv) left 60 lists
in eight canonical families with 420 orders overall, including 30
of the original 50 lists with 199 orders.

With H = 2^44, the [144H factorial](min14_peak143_factorials.csv)
and [unit products](min14_peak143_units.csv) prove that every prime
dividing Y exceeds **2533274790395904**. If the largest prime P of Y
satisfies **15063442212808266 < P ≤ 41167198360928285**, then
**v_P(S) = 1**. The 186H bound now puts P above this gap.

The [largest-prime argument](min14_peak143.md) splits the original
50 lists. Of the 30 then open, only 222333 and 23334 can occur on
the smaller side of this gap. The other 28 require P above the gap.
The [144H table](min14_peak143_orders.csv) retained the global counts.
Write T(j) = rad(S)^j / S. For 0.168 ≤ T(3) ≤ 234.5, only 234 and
2334 remain in the canonical family, with nine orders. For the same
interval at T(4) only 823 remains in that family. If 1/2 ≤ T(j) ≤ 2
for an integer j ≥ 2, every S = U² V³ has **|U − V| > 9.78 · 10^49**.
No such interval is assumed globally.

The previous [108H factorial](min14_ratio143_factorials.csv)
proves that every prime dividing Y exceeds **1899956092796928**.
The [unit products](min14_ratio143_units.csv) give the same bound.
The global counts are unchanged.

The [simultaneous gap for the bases](min14_ratio143.md) applies to every
S = U² V³, including bases with common factors. At 108H the result was as follows.
If **1/2 ≤ T(j) ≤ 2** for any integer j ≥ 2, then
**|U − V| > 2.16 · 10^49**. The [108H order table](min14_ratio143_orders.csv)
leaves 42 orders at j = 3 and 11 at j = 4 in this interval. Of these,
13 and one respectively are canonical. For 0.095 ≤ T(4) ≤ 850, the only
canonical order is 823. No such interval is assumed globally. If S is
powerful then T(5) > 2677107.

The earlier [72H calculation](min14_wheel143.md) proved that
every prime dividing Y exceeds **1266637395197952**. It adds six
[exact factorial residues and inverses](min14_wheel143_factorials.csv)
and twelve [unit products](min14_wheel143_units.csv). The global counts
above are unchanged. At that stage, for powerful S,
**T(5) > 470965**. In the canonical family T(5) > 10^39, and
**0.823 ≤ T(4) ≤ 850 forces order 823**. For 1/2 ≤ T(3) ≤ 2 the
[72H table](min14_wheel143_orders.csv) leaves 13 canonical orders,
down from 18 at 30H. Neither interval is assumed globally.

The earlier [square and ninth-power tests](min14_powerpairs143.md)
excluded Y = x² y⁹ even with common factors, eliminating (2,9),
(2,4,7) and (2,2,2,7).

The [square and fifth-power extension](min14_order1400.md) proves
that the squarefree part of Y exceeds **1400 · 10^18** and that
Y = z² w⁵ requires z > 220 · 10^18. Ten more orders by increasing
prime are impossible. The [table at that stage](min14_order1400.csv)
left 422 orders overall and 200 canonical orders.
For every Y = x² y³ with 10^(-70) ≤ x²/y³ ≤ 200, some prime
occurs in Y with exponent exactly three.

The earlier [30H factorial calculation](min14_six143.md) proves
that every prime divisor of Y exceeds **527765581332480**. The
[factorial archive](min14_six143_factorials.csv) extends the original
27H file by one exact factorial at 30H. The [eight unit products](min14_six143_units.csv)
also prove the prime bound using just two of the new progressions
and the old 27H record.

The [square-divisor comparison](min14_excess143.md) gives
|(30030x)^12 − S^5| > 10^1221 for every x² dividing Y.
If S is powerful and rad(S)^12/S^5 ≥ 10^(-92), all prime
exponents of Y are 2 or 3. In the interval [1/2,2] for this ratio,
[eight lists with 21 orders](min14_excess143_orders.csv) remain.
This interval is not assumed in the global counts.

At 30H the lower bound on T(5) for powerful S was 11042.
For |T(4) − 1| ≤ 4 · 10^(-26) the [30H table](min14_six143_orders.csv)
leaves only **237, 273, 327, 372, 283, 823**. Only 283 and 823
are canonical. Among the original 50 lists, if 0.939 ≤ T(j) ≤ 2
for any integer j ≥ 2, there are 16 candidate orders at j = 3
and two at j = 4. These restrictions depend on the ratio. The
global counts at that stage were 61 lists and 422 orders.

The [fourth-power comparison](min14_trace143.md) proves that for
every positive x with x² dividing Y, |Y − x⁴| > 10^183.
If S is powerful then |S − rad(S)⁴| > 10^195.
In the canonical family, 0.182 ≤ rad(Y)⁴/Y ≤ 1.004 forces **823**
in increasing prime order. Across all families, a ratio within
10^(-23) of 1 leaves only 273, 372 and 823. These are conditional
restrictions in the [order table](min14_trace143_orders.csv).
No upper bound on the distance from 1 is assumed globally.

A [simultaneous gap](min14_jointgap143.md) holds for **every** product
S = PQ of two perfect powers greater than one and every integer k ≥ 2.
Either |P − Q| > 10^114 or |rad(S)^k / S − 1| > 1.9 · 10^(-10).
If both P/Q and rad(S)^k / S are between 1/2 and 2 inclusive, only
17 prime orders of Y remain. In the canonical family this leaves
[just five orders](min14_jointgap143_orders.csv), all with k = 3.
The proof also gives simultaneous gaps for F = S/(2^11 · 3^5) and Y.

Every factorization of Y into at least two integers greater than one
has a [gap above 10^11 between consecutive factors](min14_centers143.md)
after sorting, including the prime factorization. This uses 24 translated
factorial intervals and an integer bound on the sum of the factors.
If Y is powerful and the largest and smallest primes differ by at most
110000000000, their total multiplicity is 12 or 14 and the two sides
of the gap have equal weight. The [restricted orders](min14_centers143_orders.csv)
give 11 lists in that range, including 5 of the canonical 30.

For Y = x^m y^n with positive bases and 2 ≤ m < n, the
[representation audit](min14_powerpairs143_lists.csv) gives n ≤ 7
and at most three representations across all pairs. The only list then left
with an individual prime exponent of nine was
(2,3,9). See the [proof and replay](min14_powerpairs143.md).

The [second cubic scan](min14_cube6500.md) proves z > 6500 · 10^18
in every Y = z² u³. If a prime r has exponent 6, 8 or 9 in a
powerful Y, some other prime exceeds 4r. In the 30 canonical
square-cube lists the largest prime can therefore have exponent
only 2, 3 or 4. The [original 50 lists](min14_cube6500_lists.csv)
are audited individually, including the 20 earlier exclusions.

The [radical comparisons](min14_rad3.md) separate these 30 cases.
In 28, rad(Y) > 2.9 · 10^63. In (2,3,8) and (2,3,9), rad(Y) < 9 · 10^61.
All 30 imply |S − rad(S)³| > 10^216. Among the 61 lists at that stage, a
powerful S with |S − rad(S)³| ≤ 10^215 requires (2,3,5) or (2,2,3,5).
The [two offset sweeps](min14_rad3.csv) rule out a difference of at
most 2 · 10^214 in absolute value for any powerful S at d = 143.
The [table](min14_rad3_lists.csv) retains the global counts.

The [weighted-sum sieve](min14_gap143.md) gives |x − y| > 10^30
for every Y = x² y³, including bases with a common factor. There are
at most two such pairs. If both occur, one has x > 10^32 y and the
other now has y > 8848685747 x. Of the 265 orders of the 30
canonical lists, the [previous audit](min14_order143.csv) left 205.
The square and fifth-power extension removed five of these.
The completed cubic sieve removes one more.

The [sixth-root window](min14_balance143.md) gives |x² − y³| > 10^96
in every such representation. Two interval sweeps agree at three
cutoffs. If 10^(-17) ≤ x²/y³ ≤ 167, the representation is unique
and the new fifth-power test reduces the [earlier comparison](min14_balance143_orders.csv)
from 16 lists to 14 in that range. They have 60 orders, including
10 canonical lists with 34 orders. The overall counts at that stage were 61 and 30.

The [seventh-power scans and radical comparison](min14_radical143.md)
show that, if Y is powerful and Y ≥ rad(Y)^5, then Y = p³ q⁵ r⁷
with distinct primes. The 186H bound now excludes that list.
The [30H bound](min14_six143.md) sharpens
the ratio to 1 < r/p < 48. The bound z > 183000 · 10^18
for Y = z³ w⁷ is used in the new exclusion above.
The [fifth-power gap](min14_fifth_gap143.md) gives |p − r| ≥ 122
in (3,5,7) and |rad(Y)^5 − Y| > 10^219 in all remaining lists.

### Earlier reductions for d = 143

The [power-class calculations](min14_cosets143.md) reduced the count
to 64 lists, including 31 in the canonical square-cube family.
In particular (3,4,6) was excluded. If every prime
exponent of Y is at least four, the only remaining possibility is
Y = p⁴ q⁵ for distinct primes. See the [70-row audit](min14_cosets143_lists.csv)
and the [cubic computation](min14_twocubes.md).

The [two-base power tests](min14_twobase143.md) previously left 70
lists in 10 coprime families, including 32 in the canonical square
and cube family. They rule out Y = x³ y⁸ and Y = x⁵ y⁶ even with
common factors, eliminating (3,8) and (5,6). The [earlier audit](min14_twobase143_lists.csv)
gave an ordering in (2,9), now superseded by the exclusion.

The [four-factor cube base argument](min14_cube127.md) previously left
72 lists, including 33 in the canonical square and cube family.
For any Y = z² u³ with Ω(u) ≥ 4, that
cube scan and the 27H factorial bound force z to be prime and strictly
larger than every prime of u. This excludes (3,5,6) and (3,3,3,5).
Nine of the 33 cases have a stronger prime bound. See the linked note
for the scan output, controls and replay.

The [prior factorial and square-class calculation](min14_frontier143.md)
left 74 lists. The [row audit](min14_frontier143.csv)
tracks all 106 previous lists. The [complete run](min14_long143.csv)
reproduced the recovered 21-row large prefix and continued through
27 · 2^44 = 474989023199232 with all residues and inverses checked. The [three further
intervals](min14_tail143.csv) give b > 24 · 10^18. At this stage the
20th large row and this squarefree bound sufficed for the reduction to 74,
including the exclusion of (2,2,9). The 27th row gives the same 74
lists even with the earlier bound b > 21 · 10^18. See the replay instructions for
the required C++ computations.
The [direct classification](min14_base143.md) recovers the earlier 33 cases
from the two bases alone. A nonsquarefree B forces A to be prime.
The [character check](min14_adjacent143.py) gives further conditions
from d=142.

Assuming the explicit Baker inequality in the [older two-case proof](min14_split.md)
leaves 89, 117, 129, 132 and 143. That extra reduction is conditional.

## Reproduce from the repository root

Use Python 3.11+ in an isolated environment. The dependencies below are
specific to this experiment.

```sh
python -I -S -O experiments/min14_d142.py
python -S -O experiments/min14_d142_tests.py
python -m pip install python-flint==0.9.0 cypari==2.5.7
python -O experiments/min14.py
python -O experiments/min14.py --pari
python -O experiments/min14_negative.py
```

Both verification modes check 151 explicit valuation-one primes. The four
negative tests exercise a missing entry, a composite number, an incorrect
prime assignment and an overlap with the unresolved list.

## Exhaustiveness

If a prime divides a prefix sum exactly once, appending factorials with
indices at least twice that prime preserves valuation one. Thus taking
the smallest such witness up to 2000 gives a complete finite range for
the next index. The first witness is 11, so b runs from 15 through 21.
For these seven b the next primes in order are 11, 11, 13, 11, 13, 11, 11.
The recursion checks every admissible third index and requires a witness
at every proper prefix. A full tuple with valuation one is excluded.
All 167 remaining leaves have the prefix (14,17,24). In particular, 283
divides this prefix sum exactly once, giving d < 566.

Of the 167 leaves, 100 have witnesses up to one billion. The previous
finite classification also removed d=47, now checked directly with a
45-digit prime. The remaining 66 indices are embedded in INITIAL.
50 of these 66 are now excluded. The exclusions do not rely on trusting
the earlier candidate list, since coverage is checked against all 167 leaves.

## How to read the evidence

The fixed prefix sum is 620448402089014045747200. Removing small prime
powers from this sum plus d! sometimes leaves a prime, as for d=69,71,74,116.
In other cases a single prime divisor suffices. Standard integer arithmetic
in FLINT and PARI supplied candidates. The search is dispensable for
reproduction. WITNESS records the actual prime for every excluded leaf.
The default verifier uses FLINT primality and exact factorial sums. The
second uses PARI isprime and modular products for the supplied witnesses.
Both share the same enumeration. Each requires S mod p² to be nonzero
and divisible by p. No probable-prime result alone is accepted.

For every remaining d, the valuations at 2 and 3 are 11 and 5 respectively,
as already true of the fixed prefix. Both valuations of d! are larger for
d at least 25. An exponent of a perfect power would divide both 11 and 5,
so these candidates concern powerful numbers only.

## Historical checks on the original 17-index snapshot

The tables below preserve d=142 as a regression input. They predate
its direct exclusion. The current list is at the top of this page.

### Square-class bound and conditional six-case reduction

[Full argument and commands](min14_split.md) · [Two-case results](min14_split.csv) · [Exponent multisets](min14_patterns.csv)

The squarefree part of each of the 17 reduced sums exceeds 10^16,
unconditionally. For d = 149, if the sum is powerful with exactly 12
distinct primes in R, then exactly two or three of those primes are
cubed and all the rest are squared. The sum remains unresolved without
additional hypotheses.

Assuming Baker's explicit abc inequality, the new argument also excludes
149. At that stage six conditional cases remained.

### Earlier necessary condition for the 17 residuals

The [squarefree kernel check](min14_kernel_notes.md) gives a conditional
bound. Divide the sum by 959920164403200 to obtain R. If R is powerful,
write R = a²b³ with b squarefree. Then b > 10^13 for all 17 indices.
This does not exclude a tuple with larger b. C++ and Python independently
obtained 36,489 cube divisibility checks per index and zero hits.
Run the control tests with `python -O experiments/min14_kernel_test.py`.
They include an artificial hit exactly at the upper endpoint.

The follow-up direct search was time-limited. No unresolved search or
timeout is counted as evidence against powerfulness. The list above only
changes when an explicit valuation-one prime or other proof is verified.

### Earlier conditional abc analysis (superseded by the two-case reduction)

[Integer comparison and proof](min14_abc.md) · [17-row table](min14_abc.csv)

A powerful sum for any listed d ≥ 172 would contradict Baker's explicit
abc inequality on the corresponding coprime triple. Assuming that inequality
leaves 89, 117, 129, 132, 142, 143 and 149. This is a conditional reduction
only, recorded before the d=142 certificate.

Both a segmented prime sieve and an independent primorial gcd calculation
verified that all 17 reduced sums R are free of prime factors ≤ 10^9.
Exact root checks exclude perfect powers for R itself. Additional direct
valuation searches for 89, 117, 129 and 132 each reached a 360-second
wall-clock limit without a new witness. These timeouts imply no exclusion.

In the follow-up for d=149, a bounded FLINT search produced no new
witness for this index. The separate PARI attempt reached 190 seconds.
The shared 480-second direct search returned ten inconclusive rows before
the limit. Only the square-class checks and exponent bounds cover all
17 indices in this follow-up. No timeout is used as a mathematical input.

### Unconditional update for d = 143 and 142

[Proof and replay](min14_pair.md) · [Complete exponent lists](min14_pair_list.csv) · [All 17 indices](min14_pair.csv)

Without assuming abc, a powerful reduced sum in either case would have
at most nine distinct prime factors. At that endpoint the only possible
exponents are twos and threes with one, two or three threes. The prime
coverage now reaches 40 billion. Local cube, fifth and seventh power
conditions further reduce the permitted exponent multisets to 456 for
143 and 453 for 142. Neither index was excluded by this test alone.

### Joint exponent update for the adjacent pair

[Joint argument and replay](min14_joint.md) · [All 909 rows](min14_joint_patterns.csv)

The new squarefree lower bound for these two indices is 10^18. Combining
it with higher-power conditions removes 49 of 453 patterns at d=142 and
46 of 456 at d=143, leaving 404 and 410 respectively. These are sorted
exponent lists for the reduced numbers, not new sums. In particular
p^4 q^9 and p^5 q^11 are impossible for either reduced number. The
nine-prime cap is unchanged. The later prime witness supersedes the d=142 row.

The unit-residue lemma explains why the affine relation alone gives no
contradiction when prime bases are relaxed to arbitrary residue units.
The reductions instead use both the modular conditions and the exact sizes.
