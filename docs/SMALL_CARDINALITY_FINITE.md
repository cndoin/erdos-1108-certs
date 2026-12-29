# Finiteness with two terms and with three terms starting at 2 or above

For distinct positive indices the following implications hold.

* If $a!+b!$ is powerful and $a<b$, then $b<10^{18}$.
* If $a!+b!+c!$ is powerful and $2\le a<b<c$, then $c<10^{18}$.
* The same conclusions cover all perfect powers of exponent at least two. They also bound the corresponding sets of **values**, since the bounds on the indices are absolute.

The proof uses [the spectral Lean results](../spectral/README.md) and two published prime estimates. It does not require enumeration of the billions of possible triples. The large-minimum proof below is a paper argument for review. It is a shorter application of the valuation argument of [Brindza and Erdős](https://doi.org/10.1017/S1446788700033255) and the effective estimates in the [project manuscript](../paper/erdos1108.tex). The remaining three-term family $1+a!+b!$ with $2\le a<b$ is outside the second conclusion.

For the family starting at 1, the [two-tail exponent argument](TWO_TAIL_EXPONENTS.md) gives finiteness for the union of exponents that do not divide 24.

## Bounded minimum

For $a=1$ in the two-term problem, use `powerful_cutoff` with shift 1. For $2\le a\le10^7$, Bertrand's theorem gives a prime $a/2<p\le a$. It occurs once in $a!$. If $b\ge2p$, all subsequent terms vanish modulo $p^2$, a contradiction. Thus $b<2a\le2\cdot10^7$.

In a three-term sum, $c\ge10^{18}$ would force $c<1000b$ by `penultimate_effective`, contradicting this bound for $b$. See [SmallCardinality.lean](../spectral/SmallCardinality.lean) for the kernel-checked implications `two_small_min` and `three_small_min`. They use the positive prime-factor predicate of the main project.

## Excluding the large minimum

Suppose $a\ge10^7$, write $x=a/2$ and $L=\log x>15$. Let $\vartheta(t)=\sum_{p\le t}\log p$. We use [Dusart, *Explicit estimates of some functions over primes*, Theorem 4.2 and Proposition 5.4](https://doi.org/10.1007/s11139-016-9839-4). The two inputs are a prime in $(x,x(1+L^{-3})]$ for $x\ge89693$ and
$$
 |\vartheta(t)-t|<0.2t/\log^2 t \qquad(t\ge3594641).
$$

For every prime $p\in(x,a]$, $v_p(a!)=1$. Powerfulness therefore forces $p$ to divide the sum divided by $a!$. As above the second index satisfies $b<2p$. Applying this to the prime from Dusart gives $b-a<a/L^3$. Put $A=1+b!/a!$. Since $\log b<L+2$,
$$
 \log A\le\log 2+(b-a)\log b < 1.14\,a/L^2.
$$
Here $a/L^2$ is increasing and exceeds $39000$ at the lower endpoint.

Set $t=x+2a/L^2<a$. If there are just two terms, every prime in $(x,t]$ divides $A$. The same holds for three terms if $c\ge2t$, because $c!/a!$ then contains $2p$ for every such prime. However,
$$
 \vartheta(t)-\vartheta(x)>
 \left(2-0.2(1+2/L^2)\right)a/L^2>1.79\,a/L^2>\log A.
$$
This excludes the two-term case and forces $c-a<4a/L^2$ in the three-term case. Now
$$
 \log(1+b!/a!+c!/a!)<\log 3+4a(L+2)/L^2<0.303a.
$$
The product of the primes in $(x,a]$ divides this cofactor, while
$\vartheta(a)-\vartheta(x)>(0.5-0.3/L^2)a>0.498a$. This is a contradiction.

## Exact square cases

The [classification with unbounded final index](../experiments/square_windows/unbounded_last.md) and `class1` give precisely $\{1,4\},\{1,5\},\{1,7\},\{4,5\}$ for two terms. For three terms with $a\ge2$, the previous arguments force $b<2\cdot10^7$, so the same classification gives only $\{4,5,7\}$, with root 72. These deductions use finite calculations as well as the paper argument and the Lean results.

For comparison, the earlier full prefix scan through $10^7$ returns the four exceptional pairs $(2,3),(4,5),(6,9),(10,12)$ at its no-witness stage. The last two pairs are checked separately. The two stage-one triples $(14,17,24)$ and $(16,20,22)$ fail at 283 and 23 respectively. The C scan alone leaves large cofactors, so the accompanying certificate check matters. The following commands reproduce that stronger prefix check independently of the finiteness proof.

```sh
python -B experiments/run_effective_r2_r3_scan.py
python -B experiments/verify_certificates.py --run-negative-tests
python -B experiments/verify_paper_constants.py
```

The run covered 237,181,480 pairs and 5,399,326,613 triples. All 217 certificates passed, including the exceptional prefix ranges, and all eight invalid test inputs were rejected. The conclusion about the total number of **powerful** sums above is finiteness. This computation does not enumerate every powerful value of $1+n!$, $8+n!$ or $144+n!$.
