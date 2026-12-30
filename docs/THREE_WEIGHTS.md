# One floor direction separates every target for three weights

**Unconditional combinatorial result.** Let $a<b<c$ be positive integers. There exists a nonempty open interval of positive $t$ such that, for **every** representable integer $V\ge0$, the minimum of
$$
                x\lfloor at\rfloor + y\lfloor bt\rfloor + z\lfloor ct\rfloor
                \quad\text{over}\quad
                ax+by+cz=V,\qquad x,y,z\in\mathbb Z_{\ge0}              \tag{1}
$$
is unique. There is no upper bound on $a,b,c,V$. The same interval works simultaneously for all $V$.

In particular [the separation conclusion for powers](FLOOR_SEPARATION.md#1-setting-and-conclusions) holds with **any three positive initial positions**, irrespective of their rational relations. This application retains the thin group and external height assumptions there.

## 1. Reduction and the coprime case

Dividing the weights and target by their common weight gcd and rescaling $t$ reduces to $\gcd(a,b,c)=1$. Write
$$
                 c=jb+r,\quad 0\le r<b,\quad j\ge1,\qquad
                 g=\gcd(a,r),\quad D=a/g,\quad M=y+jz.
$$
Thus the target is $a x+b M+r z$ and $\gcd(b,g)=1$.

If $g=1$ take $t$ just above $1/b$. The floor vector is $(0,1,j)$, so the price is $M$. Every minimizer has $z<a$, since replacing $a$ copies of $c$ by $c$ copies of $a$ strictly lowers the price. For two minimizers the equality of $M$ forces $r(z-z')$ divisible by $a$. This gives $z=z'$ by coprimality and the range bound. Then $y,y'$ and $x,x'$ coincide as well.

## 2. Constructing the interval when $g>1$

We seek a floor vector $(h_1,h_2,h_3)$ such that
$$
          ah_2-bh_1=u,\qquad ah_3-ch_1=w=ju+g,\qquad D\le u<2D .       \tag{2}
$$
Choose an integer $h_1$ modulo $D$ solving
$$
                     (r/g)h_1\equiv-1\pmod D.
$$
This is possible by coprimality, with the condition empty if $D=1$. Take the unique $u\in[D,2D)$ congruent to $-bh_1$ modulo $D$. We can adjust $h_1$ by a multiple of $D$ to make $bh_1+u$ divisible by $a=gD$, since $b$ is coprime to $g$. Take the representative $0\le h_1<a$. Then $ch_1+w=j(bh_1+u)+rh_1+g$ is also divisible by $a$, giving integral $h_2,h_3$.

For (2) to come from floors it suffices that
$$
                     0<u<b,\qquad 0<w<c,\qquad -ab<bw-cu<ac .         \tag{3}
$$
Indeed write $at=h_1+\theta$. The three open intervals for $\theta$ are
$$
         (0,1),\qquad (u/b,(u+a)/b),\qquad (w/c,(w+a)/c).
$$
The conditions in (3) make them pairwise intersect, hence their common intersection is nonempty.

We have $u<2D\le a<b$. For $r>0$ we have $g\le r$, hence $w=ju+g<jb+r=c$. When $r=0$ we have $D=1$, $u=1$, $j\ge2$ and $w=j+a<jb$, since $b\ge a+1$. Finally $bw-cu=bg-ru$ is strictly between $-ab$ and $ac$ since $r<b$, $u<a$, $g\le a$ and $b<c$. This proves (3).

## 3. Why the minimizer is unique

Multiplying the price in (1) by $a$ and subtracting $h_1V$ gives
$$
                            u M+g z .
$$
An optimizer has $z<D$. Indeed $D$ copies of $c$ can be replaced by $jD$ copies of $b$ and $r/g$ copies of $a$, leaving $M$ fixed and decreasing $z$ by $D$.

At fixed target, $bM\equiv V\bmod g$ fixes $M$ modulo $g$. Distinct $M$ values give $u M$ values separated by at least $ug\ge Dg$. The full range of $g z$ on the remaining candidates is only $g(D-1)$. Therefore two minimizing prices must have the same $M$, then the same $z$, and finally the same $y$ and $x$. This completes the proof.

## 4. Application to three positive positions

Take $k=3$ in [the floor test](FLOOR_SEPARATION.md). Rank at least two is already covered by its line argument. In rank one write $(\nu_1,\nu_2,\nu_3)=\lambda(a,b,c)$ with primitive positive integer weights and $\lambda>0$. The least omitted weight $s$ equals $\lambda V$ for an integer target $V$. When it has at least two representations, use (1) with a parameter inside the open interval avoiding the finitely many additional breakpoints of $Vt$. The floor test holds at $t/\lambda$, since every floor sum is at most $\lfloor Vt\rfloor$ and the minimum is unique. A single representation uses the negative parameter in the [longest representation argument](FLOOR_SEPARATION.md#3-analytic-separation-criteria).

Consequently under the stated hypotheses a power requires $s>v$ and $\liminf d_0/(\log N/\log\log N)^2>0$. In particular a fixed bottom sum followed by three thin groups and an unrestricted tail beyond the cut is excluded. Nothing here requires the tail to have finitely many limiting positions.

## 5. Exact controls

Run `python -B -S -O experiments/three_weight_direction.py`. The [script](../experiments/three_weight_direction.py) constructs the intervals for 22,375 primitive triples with $c\le55$, including 546 with $b\mid c$. It independently computes all minimizing partition counts through $4c$ for each triple, checking 1,928,105 representable positive targets of which 981,224 have multiple representations. The proof of the unbounded result is in Sections 1–3.
