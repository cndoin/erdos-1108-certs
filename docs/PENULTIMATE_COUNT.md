# Counting after the penultimate-index bound

**Paper proof for review.** For every fixed $r\ge3$ and $X\ge3$, each of the following counts of $r$-element subsets of $\{1,\ldots,\lfloor X\rfloor\}$ is
$$
                      O_r\!\left(X^{r-3}(\log X)^{18+[r=3]}\right).
$$

1. Sums of factorials equal to a perfect power, in union over **all** exponents at least two.
2. Powerful sums in any **one** prescribed square class $b y^2$, uniformly in $b\ge1$.

Here $[r=3]$ is 1 for triples and 0 otherwise. In particular there are $O((\log X)^{19})$ perfect-power triples, and the same bound applies to four terms with minimum at least two. For four terms overall we get $O(X(\log X)^{18})$. These are upper bounds which grow with $X$. Counting all powerful sums by summing the second assertion over square classes would require a separate estimate.

This supersedes the exponents in [the earlier two-index count](TWO_INDEX_DETERMINANT.md). The main change is that we can now discard all small penultimate indices in both counts. Two more changes keep the estimates uniform in the exponent.

## 1. Two last indices on the same scale

Work on $Y\le n<2Y$ with $Y$ dyadic and $n$ the maximum index. Write $u<n$ for the penultimate index and $P$ for the preceding $r-2$ indices. Let $m=\min P$ and $c=\sum_{i\in P}i!$. All sums under consideration are powerful. Hence

* $m$ is bounded in terms of $r$ by [Brindza and Erdős, Theorem 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6600AEB6CBA4CE2449231E9796E82BDC/S1446788700033255a.pdf/div-class-title-on-some-diophantine-problems-involving-powers-and-factorials-div.pdf#page=2).
* $u>n/25$ for all sufficiently large $Y$ by the [Lean cut inequality](../spectral/Cut.lean) applied at $n$.

For a fixed prefix, fixed prime $q\le C_0\log(2Y)$ and fixed $b\ge1$, we claim that the number of pairs with
$$
                    c+u!+n!=b y^q,\qquad u>n/25
$$
is $O_{m,C_0}((\log(2Y))^{18})$. No extra power of $q$ is needed in this range.

Use [Sections 1 and 2 of the determinant proof](TWO_INDEX_DETERMINANT.md#1-two-variable-indices-in-a-short-box) with $a=u$. The dyadic $A$ there satisfies $Y/50<A\le Y$, giving a bounded number of such scales. The height estimate on its last coordinate improves to
$$
                 \log z\le\log y\le C Y\log(2Y)/q
$$
since $b\ge1$. Accordingly use
$$
                 L=2\left\lceil C_m(Y/A)\log(2Y)/q\right\rceil
$$
in the determinant and keep the same box size. In the comparison of (4) and (5) there, the last-coordinate cost relative to $RLA$ is still at most $C/(2C_m)$. The box cost is unchanged and $\log R/(LA)=o(1)$ uniformly even if $L$ stays bounded. The count of modified columns is still a fixed positive fraction of $R$ for every even $L\ge2$ in either dimension.

Thus the elimination degree is now $K=qL=O_{m,C_0}(\log(2Y))$. The [factorial curve lemma](FACTORIAL_CURVE.md), including separate treatment of the coordinate lines by the one-variable determinant, costs $O_m(K^{15}\log(2Y))$ per box. There are $O_m(\log^2(2Y))$ boxes. This proves the claim.

There are $O_r(Y^{r-3})$ prefixes. Taking $q=2$ proves the second count on a dyadic interval. For the first count take $b=1$. If $m\ge2$, the possible prime exponents are bounded in terms of $r$: in a sequence with $q\to\infty$, extract a nonempty fixed initial segment followed by indices tending to infinity. Its sum exceeds one and any prime order there persists, which contradicts divisibility of that order by $q$. A bounded maximum is immediate as well.

In fact for $m\ge2$ the **second** index is also bounded. There is a prime $m/2<p\le m$ by Bertrand's postulate (immediate for $m=2,3$). Its order in $m!$ is exactly one. If the next index were at least $2p$, this order would persist, contrary to powerfulness. Thus for $r\ge4$ there are only $O_r(Y^{r-4})$ prefixes in this case, saving another factor $Y$ in both counts.

## 2. Large prime exponents when the minimum is one

Take $C_0$ a sufficiently large absolute constant. For $q>C_0\log(2Y)$ and a fixed $P$, there is at most **one pair** $(u,n)$ per prime $q$. Indeed, with $d=\lfloor Y/25\rfloor$, every root satisfies
$$
       y^q\equiv c\pmod{2^{v_2(d!)}},\qquad 0<y<2^{v_2(d!)} .
$$
The second inequality follows from $\log y\le C Y\log(2Y)/q$ and $v_2(d!)\gg Y$. Since $c$ is odd and $q$ odd, the power map on these units is injective. The root is thus unique as an integer. So is the pair, since distinct positive factorial indices give unique binary sums by factorial dominance.

Write $a$ for the second index. As $y^q\equiv1\bmod a!$, oddness of $q$ gives $2^{v_2(a!)}\mid y-1$ and hence
$$
                       q\ll Y\log(2Y)/a.                       \tag{1}
$$
For $r=3$ we have $a=u>Y/25$, so we can choose $C_0$ to exclude this range entirely. For $r\ge4$ the second index belongs to $P$. Counting all integers up to (1) and summing over prefixes gives at most
$$
             O_r\left(Y^{r-4}\sum_{2\le a<2Y}\frac{Y\log(2Y)}{a}\right)
               = O_r\left(Y^{r-3}\log^2(2Y)\right)
$$
pairs. This uses no interpolation result about the third index.

## 3. Remaining exponents

For $m=1$, $q\le C_0\log(2Y)$, even summation over all such primes without restrictions would cost only one extra log. We remove this loss as follows. Denote the third index by $t$, allowing $t=n$ for triples.

For $a\ge\sqrt Y$ one has $qt\ll Y$. To see this, in any sequence violating the bound, $q\to\infty$ since $t<2Y$. Here $q\le a^2$ for large $Y$, so the [growing-degree estimate (3) for primes](GROWING_DEGREE.md#1-separating-two-ranges-of-exponents) gives
$$
                    \log y\ge (1/2-o(1))\,t\log a
$$
with $d=1$, contradicting $q\log y\ll Y\log(2Y)$. This uses only the $q\le a^2$ case of that proof.

* For triples $a=u>Y/25$ and $t=n$, so $q$ is bounded.
* For $r\ge4$ and $a<\sqrt Y$ the number of prefix and exponent choices is $O_r(Y^{r-4}\sqrt Y\log(2Y))=O_r(Y^{r-3})$.
* For four terms with $a\ge\sqrt Y$, $t=u>Y/25$, so again $q$ is bounded.
* For $r\ge5$ with $a\ge\sqrt Y$, both $a$ and $t$ belong to the prefix and are $O(Y/q)$. The total number of prefix and exponent choices is at most $O_r(Y^{r-5}\sum_{q\ge2}(Y/q)^2)=O_r(Y^{r-3})$.

Section 1 now gives $O_r(Y^{r-3}(\log(2Y))^{18})$ per dyadic scale. Summation over the scales costs one log for triples, and a bounded factor for $r\ge4$. In the subfamily $m\ge2$, $r\ge4$, the same summation gives the stronger
$$
                 O_r\left(X^{r-4}(\log X)^{18+[r=4]}\right)
$$
for either count. All estimates are uniform in the prescribed square class in the second problem.

## Scope of the proof

The spectral restriction on the penultimate index is proved in Lean. The determinant proof has [two formal steps](../lean/AuditAuxiliary.lean). The analytic estimates, factorial curve argument and summations here remain on paper. Dropping Section 3's interpolation input and counting the small exponents trivially still gives $O_r(X^{r-3}(\log X)^{19+[r=3]})$ for the union of perfect powers. The one-class estimate and the improvements for $m\ge2$ do not use Section 3.
