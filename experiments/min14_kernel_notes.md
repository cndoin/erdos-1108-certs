# A necessary condition for the minimum-14 residuals

This check concerns the 17 indices from commit 85ee7ab, including any
subsequently settled cases. It does not by itself exclude any full tuple.

Let S = 14! + 17! + 24! + d! and set

- D = 959920164403200 = 2^11 · 3^5 · 5^2 · 7^3 · 11^3 · 13^2
- C = 646354171
- R = S/D = C + d!/D

For every index tested, D divides d!, gcd(D,R) = 1 and D is powerful.
Consequently S is powerful exactly when R is powerful.

**Result.** If R is powerful, its representation R = a²b³ with b
squarefree has b > 10^13. Equivalently, the product of primes with odd
exponent in R must exceed 10^13 under this hypothesis. The bound applies
to the product, not to each individual prime.

Indeed, for a powerful integer each odd prime exponent is at least
three. Taking b to be the product of the primes with odd exponent leaves
R/b³ a square. The search below even allows non-squarefree b.

For all 17 indices, R ≡ 3 modulo 8 and R ≡ C ≠ 0 modulo every odd prime
p ≤ 89. Both programs check these conditions. In any representation
R = a²b³ one has R = (ab)²b. Thus b ≡ 3 modulo 8. For each such p,
b lies in C times the nonzero squares modulo p. Equivalently, bC is
a nonzero square modulo p. Every surviving b must also satisfy b³ ∣ R.

## Exhaustive verification

The C++ program builds all allowed classes using the odd primes through
29 in increasing order and explicit squares. There are 1,995,840 classes
modulo 25,878,772,920. Their progressions give 771,226,684 integers in the
inclusive interval [1,10^13]. Filtering through 89 leaves 36,489 integers.
None passes the cube divisibility check for any of the 17 values of R.

The Python program builds the classes in reverse prime order by modular
inversion, checks square classes with Euler's criterion and represents
progression offsets by bit masks. It gives the same 36,489 checks per
index. All cubes and factorials use exact integers. No primality or
factorization heuristics enter this bound.

From the experiments directory, run either or both commands below.
Python needs only its standard library. The C++ check needs Linux with
64-bit unsigned long, GCC and the GMP development headers and libraries.

```sh
python3 -O min14_kernel.py
g++ -std=c++17 -O3 min14_kernel.cpp -lgmpxx -lgmp -o /tmp/min14-kernel
/tmp/min14-kernel
```
