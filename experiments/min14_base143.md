# A direct classification of the square and cube bases at 143

Take the [canonical coprime family](min14_groups143.md) Y = A² B³.
Both bases exceed one. A prime whose exponent in Y is even belongs
to A, so all multiplicities in B are odd. The following derivation
uses only the 20H factorial bound, square and cube scans and a noncube
witness. It is independent of the 106 input rows and of all fifth and
higher power scans.

**At least one base is squarefree.** More precisely, if B is not
squarefree then A is prime and B is either p³ or p³q for distinct
primes p,q. Otherwise B has between one and four prime factors.
Here is the complete classification remaining under these restrictions.
A partition lists the prime multiplicities in A, so (4) means a fourth
power of one prime and (2,2) means the square of a product of two.

| Multiplicities in B | Maximum Ω(A) | Omitted partitions of A up to that maximum | Remaining |
|---|---:|---|---:|
| (1) | 5 | (3), (5) | 16 |
| (1,1) | 4 | (3), (4) | 9 |
| (1,1,1) | 3 | (3) | 5 |
| (1,1,1,1) | 1 | none | 1 |
| (3) | 1 | none | 1 |
| (1,3) | 1 | none | 1 |

## Proof

Set K = 20 · 2^44 and L = 24 · 10^18. The [frontier calculation](min14_frontier143.md)
gives p > K for every prime in Y and rad(B) > L, since rad(B) equals
the squarefree part of Y. Here rad is the product of distinct primes.
As K^16 > Y, we have 2Ω(A) + 3Ω(B) ≤ 15. Thus Ω(B) ≤ 4 and the six
rows exhaust its odd partitions.

When B is prime, Ω(A) ≥ 6 would give Y > K^12 L³ > Y.
When B = p³, Ω(A) ≥ 2 would give Y > K^4 L⁹ > Y.
The other caps follow directly from the weight bound. In particular
B = p³q forces Ω(A) = 1 too. In these two nonsquarefree cases the
[mixed cube scan](min14_mixed143.csv) also gives A > 5 · 10^18,
since A is the sole prime with exponent nonzero modulo 3.

If A = p³ then Y is a cube, contrary to Y^10 modulo 31 being neither
0 nor 1. If A = p⁵ and B is prime, the exponent of p in Y is 10.
The [cube test for residue 1](min14_extra143.csv) gives p > 10^18.
Then Y > (10^18)^10 L³ > Y. If A = p⁴ and B has multiplicities
(1,1), the exponent 8 instead gives p > 2 · 10^18 by the mixed
cube scan. Now Y > (2 · 10^18)^8 K^6 > Y. This proves the omissions.
The numbers of partitions of 1 through 5 are 1, 2, 3, 5, 7.
Subtracting the stated omissions gives 33 cases in all.

One further consequence is that whenever A is itself a perfect
power it must be a square, with multiplicities (2), (4) or (2,2).
The only other partition without a 1 is (2,3), which has gcd one.
For a perfect power A the base B is squarefree with at most three
prime factors. These are necessary conditions. It remains possible that A and B are both
prime under these tests.

After the [arithmetic replay](min14_frontier143.md), run
`python -S -O min14_base143.py` in experiments. The [checker](min14_base143.py)
generates the partitions of A first and compares to the archived
lists only at the end.
