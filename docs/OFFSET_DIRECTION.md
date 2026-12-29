# A direction from a representation of maximal length

**Unconditional floor lemma.** This gives a sufficient condition for [separating tied weights](FLOOR_SEPARATION.md) with arbitrarily many weights. They may have gaps. We allow a different interval for each target.

## 1. Statement

Consider positive integer weights $a+di$ with $a,d\ge1$ coprime, $i$ ranging over a finite set $I$ of nonnegative integers containing 0. Fix a representable target $V$. Let $L_0$ be the maximal length of a representation and put
$$
                   r=(V-aL_0)/d .
$$
If $r=0$ then the longest representation is unique and a parameter just below 1 singles it out by minimizing the sum of floor prices.

Otherwise suppose $r=yj$ for some $j\in I$, $j>0$ and $1\le y\le L_0$. The candidate uses $y$ copies of $a+dj$ and $L_0-y$ copies of $a$. It is the **unique** minimum of the sum of floor prices throughout an open interval of parameters provided at least one of the following holds.

* $d>1$ or $j\nmid a$.
* No multiple of $j$ among $2j,3j,\ldots,yj$ belongs to $I$. In particular this holds when $y=1$.

The second condition addresses an equality case. For instance, for weights $6,8,10$, $a=6,d=1,I=\{0,2,4\}$, target $16$ and $j=2$, the specific construction below ties $8+8$ and $6+10$. The choice $j=4$ instead gives a unique minimum.

## 2. Proof

Write $m=a+dj$ and $B=\lfloor a/j\rfloor+1$, so $0<Bj\le m$. Choose integers $P,F$ solving $aF-dP=B$ by coprimality. Put
$$
                  t_0=(P+jF)/m .
$$
By adding a common integer shift to $t_0$ via $(P,F)\mapsto(P+a,F+d)$, take $t_0$ positive. The key identity is
$$
             (a+di)t_0=P+iF+(j-i) B/m.
$$
For $t$ on a sufficiently short open interval immediately to the **left** of $t_0$ we have
$$
  \lfloor(a+di)t\rfloor=P+iF-E_i,\qquad
  E_i=\begin{cases}
          0 & i<j,\\
          1+\lfloor(i-j)B/m\rfloor & i\ge j .
       \end{cases}                                                     \tag{1}
$$
The interval exists since $I$ is finite. In particular $E_j=1$ and $0\le E_i\le\lfloor i/j\rfloor$. If $Bj<m$, equality $jE_i=i$ is possible only for $i=0,j$. Indeed at $i=hj$ with $h\ge2$ the floor in (1) is strictly below $h-1$.

For any representation of length $L$ and total offset $R$, $aL+dR=V$ gives
$$
                 L=L_0-dk,\quad R=r+ak,\qquad k\in\mathbb Z_{\ge0}.
$$
The total price is $PL+FR-\sum n_i E_i$ with $n_i$ the multiplicities. Compared with the candidate its excess is at least
$$
             kB+y-\lfloor(r+ak)/j\rfloor
                   = kB-\lfloor ak/j\rfloor>0
                          \qquad(k>0).
$$
Here $B>a/j$, which is why the strict floor cutoff matters. For $k=0$ equality requires $jE_i=i$ at every used weight. In the strict case this gives precisely the candidate. If $Bj=m$, equivalently $d=1$ and $j\mid a$, all positive offsets in a tie must be multiples of $j$ no larger than $r=yj$. The second condition rules out every one except $j$ itself.

## 3. A residue criterion for arbitrarily many positions

For an arbitrary finite set of distinct positive integer weights with minimum $a$, use $d=1$. If $V$ exceeds $a$ and $r=V\bmod a$ is positive with $a+r$ present, then $L_0=\lfloor V/a\rfloor$ is achieved by one copy of $a+r$ and the remaining copies of $a$. Take $j=r,y=1$. Multiples of $a$ have already been covered. Consequently **every set containing the integers from $a$ through $2a-1$** admits a separating interval for each representable target. There is no upper bound on $a$ or on the other weights.

For $d>1$ and offsets containing $0,\ldots,a-1$, take the unique $0\le r<a$ with $dr\equiv V\bmod a$. Representability gives $V\ge a+dr$, since the total offset of any representation is congruent to $r$ and at least $r$. Thus $L_0=(V-dr)/a$ is achieved in the same way. This allows gaps between the actual weights.

To apply these conclusions to [the factorial power case](FLOOR_SEPARATION.md#1-setting-and-conclusions), take commensurable initial positive positions and scale to integer weights. Use the first omitted weight as the target after scaling. When there is more than one representation, the unique minimum is strictly below the floor of the target on an open subinterval avoiding breakpoints. A single representation uses the negative parameter in the earlier argument. Thus under its thin-group and external height hypotheses we get $s>v$ and $\liminf d_0/(\log N/\log\log N)^2>0$ whenever this test applies.

## 4. Controls

Run `python -B -S -O experiments/offset_direction.py`. The [exact checks](../experiments/offset_direction.py) examine 54,272 directions on subsets of offsets through eight and compare 1,001,801 admissible cases against independently computed minimum counts and maximum lengths. These include 468,889 cases with $y>1$ and 87,869 in the equality branch. The test also checks the tie in Section 1 with $j=2$.
