# Factorial digits of powers of a specified base

**Unconditional paper proof and separate finite computation.** The arguments use the ordinary positive-index factorial expansion, with digit 0 or 1 at $n!$ for every $n\ge1$. We allow any number of digits. The base in $y^k$ is $y\ge2$.

## 1. Results

* For every fixed $A>0$, uniformly for $2\le y\le\exp((\log K)^A)$, the number of exponents $2\le k\le K$ such that $y^k$ has only binary factorial digits is at most
$$
                     2^{(1+o_A(1))\log K/\log\log K}.                  \tag{1}
$$
  The same bound holds in any interval of $K$ consecutive positive exponents. In particular this is $K^{o(1)}$ for each fixed base. The set of possible values of the minimum index includes 1.
* For **all** $2\le y\le10^4$ and $2\le k\le10^{100}$ there are [19 pairs giving 17 distinct integers](../experiments/base_powers_10000.json). The exponents greater than two give precisely $2^3,2^5,2^7,3^3,3^6,9^3$. The largest exponent is 7. The calculation has no prespecified bound on the factorial indices. The counts are in a different range than the repository's searches by largest index.

Neither statement gives finiteness for unbounded exponents and bases.

## 2. The tree of exponent classes

Fix a positive depth $t$. In studying $k\ge t$, for any $n\le t$ all prime powers in $n!$ supported on primes dividing $y$ divide $y^k$, since $v_p(n!)\le n$. Let $U_n$ be the largest divisor of $n!$ coprime to $y$, and $T_n$ the multiplicative order of $y$ modulo $U_n$, with order one at $U_n=1$. Then
$$
              y^k\equiv y^{k'}\bmod n!\ \Longleftrightarrow\
                         k\equiv k'\bmod T_n\quad(k,k'\ge t).
$$
Indeed apply the Chinese remainder theorem to the two parts. The residue modulo $n!$ is exactly the part of the factorial expansion below $n!$, by ordinary successive division with radices $2,3,\ldots$. We thus keep exponent classes for which these digits are all 0 or 1.

In the step to $b=n+1\le t$ put $M=n!$ and $d=T_b/T_n$. This is an integer. Each class splits into $d$ classes before the digit test, and at most two afterwards. The new residues would have to be $s$ and $s+M$ for the previous residue $0\le s<M$. In particular a split into two requires $d>1$.

Here are the restrictions on a split.

1. **Singular primes.** If $p\mid\gcd(y,b)$ then both powers are divisible by $p^{v_p(M)+1}$. Their difference cannot be $M\bmod bM$. This is [branch_stable](../spectral/BranchOrder.lean).
2. **Composite radix $b\ne4$.** Then $b\mid M$. Indeed a factorization into two distinct proper factors suffices, and for $b=r^2$, $r\ge3$, use $r$ and $2r$. If there is a split, choose powers with residues $s$ and $s+M$. By adding a multiple of $T_b$ to the second exponent we may represent these powers by $D=y^a$ and $DR$ with $R=y^u$ and $u>0$ divisible by $T_n$. Therefore
$$
             DR\equiv D+M\bmod bM,\qquad DR^d\equiv D\bmod bM .
$$
   By the first restriction $\gcd(b,D)=1$. Reducing the first congruence modulo $b$ gives $R\equiv1\bmod b$. Induction now yields $DR^i\equiv D+iM\bmod bM$. In particular $b\mid d$, as checked by [branch_return](../spectral/BranchOrder.lean). Conversely $d\le b$, since the kernel on reducing units modulo $U_b$ to units modulo $U_n$ has size at most $U_b/U_n\le b$. Thus the entire factor $b$ is necessary for a split. The inequality $d\le b$ holds also at 4 and at primes.
3. **Prime radix.** For a split, $b\nmid y$ and $T_b=\operatorname{lcm}(T_n,\operatorname{ord}_b(y))$. Thus $d\mid b-1$. If a prime $\ell$ divides this $d$, then $v_\ell(T_n)$ strictly increases, to a value at most $\log t/\log\ell$. Consequently at most $\log t/\log\ell$ prime-radix steps can have $\ell\mid d$. Intermediate increases at composite radices only reduce this allowance.

## 3. Stopping depth and count

Take an odd prime $p\nmid y$ with $p=O(1+\log y)$, which exists by the Chebyshev lower bound for the log product of primes. Set $t=\lceil(\log K)^{3A+3}\rceil$. Then $T_t>K$ for large $K$. Otherwise
$$
 \lfloor t/p\rfloor \le v_p(t!)
    \le v_p(y^{(p-1)T_t}-1)
    = v_p(y^{p-1}-1)+v_p(T_t)
    \le ((p-1)\log y+\log K)/\log p .
$$
The equality is the elementary odd-prime lifting formula. For $z\equiv1\bmod p$ the binomial expansion of $z^p-1$ adds one to the valuation, and raising to an exponent prime to $p$ preserves it. The two ends contradict the choices of $p,t$.

Stop at the first $j$ with $T_j>K$. Up to $j-1$ the product of the order ratios is at most $K$. Write $B=\log K$ and set $V=B/(\log B)^4$. Among steps up to $j-1$ the number of split levels with $d\ge V$ is at most $B/\log V$. Composite split levels with $d<V$ number at most $V+1$ including the exception at 4. Each prime split level with $1<d<V$ consumes an increase at some prime $\ell\le V$ as in Section 2. Their number is at most $V\log t/\log2=O_A(B/(\log B)^3)$. Count the last step once more. Altogether there are at most
$$
                    (1+o_A(1))B/\log B
$$
levels that split any node. Each doubles the number of surviving nodes at most. Since $T_j>K$, every final class contains at most one exponent in the interval. The at most $t$ smaller exponents add only a polynomial in $B$ and can be absorbed into (1).

## 4. Finite search and replay

The [main program](../experiments/base_powers.py) tries $2\le k<300$ by direct factorial expansion. For the other exponents it starts with the sole class modulo one, represented by 300. At each step it computes the least $d\ge1$ such that $y^{dT_n}=1\bmod U_b$ by successive multiplication. It lifts a representative $a$ to $a+iT_n$ for $0\le i<d$, retaining only those within the exponent bound and with residue below $2n!$ modulo $b!$. All lower digits have already been checked. A nonempty class at the final depth requires exact examination or causes an error. In this run all large classes disappeared by radix 93.

The [second program](../experiments/replay_base_powers.py) switches to the progression search at exponent 256. It finds local periods at each changed prime power by reducing Euler's exponent and uses their least common multiple with the old period. For radix $b$ it checks the two possible next prefixes modulo
$$
                  \prod_{p\mid b}p^{v_p(b!)} .
$$
Agreement modulo $n!$ is already known. The lcm of these two moduli is $b!$, and the two proposed residues are distinct on the changed factors. A remaining class at the end is an error. The programs agreed on all 19 pairs and their factorial indices. Both evaluated 46,552,441 large-exponent transitions. The value $729$ has the three representations $3^6=9^3=27^2$.

Run the following with Python 3.10 or newer. The first run was sharded over 20 consecutive ranges of bases ending at the multiples of 500, with six workers. The serial invocation produces the same ledger. The second command compares to the tracked result.

```sh
python -B -S -O experiments/base_powers.py --bases 10000 --depth 300 --bound 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
python -B -S -O experiments/replay_base_powers.py --jobs 6
```

CI runs smaller versions and compares the first program against direct enumeration for 79 bases, 449 exponents and three choices of depth. The two Lean lemmas check local obstructions. The full asymptotic argument and the two searches are separate from the Lean proof.

## 5. Removing the exponent bound

For $2\le y\le10000$ with a prime factor at most 100, **all** exponents $k\ge2$ give exactly the same list of 19 pairs as in Section 1. This covers 8,795 bases, including every composite in the range. The primes from 101 to 10,000 retain the finite bound in Section 4.

The [unbounded search](../experiments/unbounded_bases.py) sets $t=256$ and treats $k<t$ directly. At each level it keeps *every* exponent class with the allowed digits, with no test against a maximum exponent. In particular both exponents already known to be too large for the finite run and their possible lifts are covered. Section 2 shows these classes exactly cover all $k\ge256$ passing that level. In the whole-modulus run the representatives are chosen in $[256,256+T_n)$. In the local run they are in $[0,T_n)$, and all modular evaluations are made after adding a multiple of $T_b$ of size at least 256. This ensures stabilization without changing the class in the new modulus. The local run checks only the changed prime powers as in Section 4.

For every selected base the list of classes became empty by radix 213. Each run tested 16,272,607 lifts. The [ledger](../experiments/unbounded_bases_10000.json) gives the base, first empty radix and number of lifts in each row of its `closures` field. The logs agreed byte for byte before inclusion. Reproduce both comparisons with

```sh
python -B -S -O experiments/unbounded_bases.py --jobs 4 --check
python -B -S -O experiments/unbounded_bases.py --jobs 6 --local --check
```

As a further consequence, if any integer $z\ge2$ satisfies $z\equiv y\bmod b!$ for a row $(y,b,\cdot)$, no $z^k$ with $k\ge256$ is a factorial sum. Indeed the two powers have the same residue modulo $b!$, on which the obstruction depends. The small exponents in those lifted base classes would require a separate check.
