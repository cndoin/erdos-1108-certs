# A single inequality for each excluded coprime order at d = 143

This derivation recovers **24 lists and 152 prime orders** for
Y = A² B³ with gcd(A,B) = 1. It uses no prior list of exponents
and no fifth, seventh, eighth or ninth power sweep. The numerical
inputs still require their computational proofs. The
[93 witnesses](min14_suffix143.csv) each name one exceptional prime
by its position in increasing order. The result confirms the current
counts. It does not establish that the sum is non-powerful.

## Inputs

Let S = 14! + 17! + 24! + 143!, D = 959920164403200, Y = S/D
and U = 10¹⁸. We use four bounds.

| Input | Consequence |
| --- | --- |
| [Exact factorial at 192 H](min14_exact143.md#reproduction) | Each prime of Y exceeds K = 3377699720527872 |
| [Square classes](min14_order1400.md) | Y = z w² implies z > 1400 U |
| [Cubic classes for z²](min14_fourcube143.md#replay) | Y = z² w³ implies z > 135000 U |
| [Cubic classes for z](min14_cubetail143.md) | Y = z w³ implies z > 182126 U |

The bases are positive integers and the last three inputs permit
common factors. The exponent restrictions below use no assumption
about the relative sizes of A and B.

## A test on the final part of the prime order

Write Y as the product of pᵢ raised to eᵢ in increasing prime order.
Every eᵢ is divisible by two or three by coprimality. Some eᵢ is odd
since Y is 3 modulo 8. Some eᵢ is not divisible by three since
Y is 17 modulo 31 and 17¹⁰ is 25 modulo 31. The total weight n is
at most 14 because K¹⁵ > Y.

Choose d equal to 2 or 3. If exactly one eᵢ is nonzero modulo d,
write its residue as r. Then Y = pᵢʳ wᵈ, so pᵢ exceeds the
corresponding bound F in the table. All primes after it also exceed F.
For t = eᵢ + ... + eₖ, including the exceptional exponent, we obtain

    Y > K^(n−t) F^t.

The table gives the smallest t for which the right side is at least
Y. A dash means there is no such t ≤ n. All entries use integer
products, and all three columns are empty below weight ten.

| n | (d,r) = (2,1) | (3,2) | (3,1) |
| ---: | ---: | ---: | ---: |
| 10 | — | — | 10 |
| 11 | 11 | 9 | 8 |
| 12 | 9 | 7 | 6 |
| 13 | 6 | 5 | 4 |
| 14 | 3 | 2 | 2 |

For example, in 6332 only the last exponent is nonzero modulo 3.
It gives n = 14 and t = 2, so K¹² (135000 U)² > Y excludes
the order. In 433 only the first exponent is nonzero modulo 3,
with residue 1. Now n = t = 10, so (182126 U)¹⁰ > Y suffices.

## Enumeration and interpretation

Enumerating the allowed compositions gives 245 orders in 35 lists.
Exactly 47 orders fail only the first column, 31 only the second,
eight only the third and seven both the first and third. This accounts
for 93 distinct rejections. Taking one witness per order leaves the
following cases, grouped by the number of distinct odd-exponent primes.

| Odd-exponent primes | Largest possible even exponent | Lists | Orders |
| ---: | ---: | ---: | ---: |
| 1 | 8 | 14 | 55 |
| 2 | 4 | 8 | 84 |
| 3 | 2 | 2 | 13 |

Every remaining odd exponent is three. Assigning all even exponents
to the square gives a coprime representation in which the cube base
is the squarefree part. With three odd-exponent primes the square
base in that representation is a prime or a product of two distinct
primes. The two lists are 2333 and 22333.

The initial 35 lists are generated from scratch. Of the original 50,
18 already have weight above 14. The fresh enumeration also tests
(4,9), (3,3,8) and (3,10), which are outside those 50. All three
fail, along with eight of the 32 original lists of weight at most 14.

## Verification

From experiments run

    python3 -BSO min14_suffix143.py
    python3 -BSO min14_suffix143.py --compare

The [standalone checker](min14_suffix143.py) uses only Python's
standard library. It checks the archived factorial inverses, digests
and block counts of the numerical inputs and regenerates the witnesses.
Only the optional comparison reads the [original labels](min14_cube6500_lists.csv)
and [order table](min14_odd143_orders.csv). Recompute the numerical
inputs separately using the linked instructions.
