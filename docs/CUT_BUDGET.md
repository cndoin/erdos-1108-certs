# An inequality for every cut, including the exceptional ones

**Paper proof for review using [rational abc](MULTIPLE_GAPS.md#2-the-higher-abc-input)**
(the three-coordinate case, with no exceptional polynomial).
The [Lean file](../spectral/CutBudget.lean) checks the integer
divisibility in the proof. The [simultaneous estimate](SPLIT_PRIMES.md)
can be stronger at most cuts. The inequality here applies individually.

## 1. General form

Take positive integers $A+B=F$ and **any** positive $M\mid B$.
Write $d=\gcd(A,B)$, $g=\gcd(A,M)=\gcd(F,M)$, and put
$$
   V=\log(F/g),\qquad G=\log(MF/(AB)),\qquad
   R_F=\prod_{p\mid F,\ p\nmid M}p.
$$
Let $S$ consist of the prime divisors of $MF$. Let $R$ and $P$
be the radical and the order-one part of $AB$ outside $S$,
respectively. For every $\epsilon>0$,
$$
 \log P\ \ge\ G+V-2\log R_F-2\log\operatorname{rad}(M)
                     -\epsilon V-O_\epsilon(1).                         \tag{1}
$$
In particular, if all primes of $F$ outside $M$ occur with order at
least $q\ge2$, then $R_F^q\mid F/g$ and the term $V-2\log R_F$
is at least $(1-2/q)V$.

The integer input is
$$
                        R^2 M d^2\mid AB g P.                           \tag{2}
$$
At $p\in S$, put $a=v_p(A)$, $b=v_p(B)$ and $u=v_p(M)\le b$.
We have $u+2\min(a,b)\le a+b+\min(a,u)$ by splitting at $a=u$.
Outside $S$, $p\nmid d$ because $d\mid F$. Every prime in $R$
either contributes twice to $AB$ or once each to $AB$ and $P$.
This is `cut_radical`, which even allows extra exclusions in (2).

The primitive triple $A/d,B/d,F/d$ is supported on primes of
$\operatorname{rad}(M) R_F R$. Applying rational abc with a
sufficiently small loss gives
$$
        2\log(F/d)\le 2\log(\operatorname{rad}(M)R_FR)
                         +\epsilon V+O_\epsilon(1)
$$
since $g\mid d$. Substituting (2) cancels $2\log d$ and gives (1).
The cancellation allows a common factor much larger than $g$.

## 2. Consecutive factorial blocks

Let $A$ be the sum up to an occupied $i$, $B$ the remaining
nonempty sum starting at $n>i$, $N$ the maximum and $M=n!$.
Put $\vartheta(n)=\sum_{p\le n}\log p$.
Then $G\ge\log(n!/i!)-\log 2$. At **every** such cut of a powerful
sum there is therefore a log weight at least
$$
               \log(n!/i!)-2\vartheta(n)-\epsilon V-O_\epsilon(1)
$$
in primes above $n$ occurring once on exactly one side and not
dividing $F$. For a $q$-full sum add $(1-2/q)V$ to the bound.
The right side can be negative for short gaps.

If both sides are powerful, $P=1$. For a powerful total this forces
the gap to be $o(N)$ as $N\to\infty$. For a 3-full total it forces
$V=O(n)$ and hence $N-n=O(N/\log N)$, since
$V\ge\log(N!/n!)$. These conclusions use no bound on the number of
terms in any block.

## 3. The fixed lower sum

For a fixed positive $A$, there are **no** powerful completions by
a nonempty subset of $[n,\lfloor(2-\delta)n\rfloor]$ for all sufficiently
large $n$, for each fixed $0<\delta<1$. More generally allow
$A\ge1$ with $\log A=o(\log(n!))$, and fix $q\ge2$, $0<\delta<q-1$.
There are eventually no completions with $N\le(q-\delta)n$
having every prime above $n$ of order zero or at least $q$ in $F$.

Indeed $P\mid (A/g)(B/M)$, since $P$ is supported outside $M$
and $g\mid M$. Thus $\log P\le V-G$. By (1),
$$
                2G\le (2/q+\epsilon)V+2\vartheta(n)+O_\epsilon(1).
$$
But $G\ge\log M-\log A=(1-o(1))\log M$ and
$V\le(q-\delta+o(1))\log M$, a contradiction for small enough
$\epsilon$. This is also the one-gap abc argument. The
[bounded-completion result](SPLIT_PRIMES.md#5-bounded-completions-on-longer-intervals)
allows arbitrary lower sums satisfying the weaker gcd restriction.

[Finite checks](../experiments/cut_budget.py) cover 345,520 triples
$(A,B,M)$, with $d>g$ in 91,022 of them and equality in (2) in
31,021 of those. The external abc application is on paper.
