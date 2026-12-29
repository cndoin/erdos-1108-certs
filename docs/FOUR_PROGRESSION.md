# Two floor directions suffice for four weights in arithmetic progression

**Unconditional partition result.** For the four weights $a,a+d,a+2d,a+3d$ with $a,d$ positive integers, one can choose at most two open intervals of real parameters such that every representable target has a unique minimum floor sum throughout at least one of them. The interval used may depend on the target. The same holds for four positive real weights in arithmetic progression, as shown below.

## 1. One common direction can fail

For $(5,6,7,8)$ consider the targets 12, 13 and 14. Each has exactly two representations, all of length two. The three successive differences of the four floor prices $\lfloor it\rfloor$ for $5\le i\le8$ belong to $\{\lfloor t\rfloor,\lfloor t\rfloor+1\}$. Two differences coincide. Equality of differences 1 and 2 ties the two representations of 12. Equality of 1 and 3 ties those of 13, and equality of 2 and 3 ties those of 14.

Thus the [single direction theorem for three weights](THREE_WEIGHTS.md) cannot extend as stated even to four consecutive integers. Only the direction for the specified target is needed in [the application to powers](FLOOR_SEPARATION.md).

## 2. Length and offset

First suppose $a,d$ are coprime positive integers, dividing out the gcd and rescaling the parameter if necessary. For multiplicities $n_i$ at $a+id$, $0\le i\le3$, write
$$
              L=\sum n_i,\qquad r=\sum i n_i,\qquad V=aL+dr.
$$
Given $L$, every integer $0\le r\le3L$ is possible by using as many threes as possible, then at most one remainder and filling with zeros. For a representable $V$ the largest length $L_0$ therefore has offset $0\le r_0<a$. Otherwise we could replace $(L_0,r_0)$ by $(L_0+d,r_0-a)$. Coprimality shows all other possibilities are $(L_0-jd,r_0+ja)$ with $j$ a positive integer.

For $a\le2$, $r_0\le1$ determines a unique representation of greatest length. A parameter just below 1 assigns price $V-L$, proving the claim. Henceforth take $a\ge3$.

## 3. First direction

Let $b=a+d$ and take the unique $t\in[0,1)$ with $bt$ integral and $\{dt\}=1/b$, using $\gcd(b,d)=1$. With $p=\lfloor at\rfloor$ and $f=\lfloor dt\rfloor$, the four prices are
$$
           p+if+\delta_i,\qquad (\delta_0,\ldots,\delta_3)=(0,1,1,1),
           \qquad pd-fa=1-d .
$$
Indeed $\{at\}=1-1/b$ and $b>2$. The same prices persist on a short open interval just to the right.

For fixed $L,r$ the minimum is $pL+fr+\lceil r/3\rceil$, by minimizing the number of positive offsets. At a step $(L,r)\mapsto(L-d,r+a)$ this minimum increases by at least $d-1+\lfloor a/3\rfloor>0$. Thus every winner has length $L_0$. If $r_0\equiv0$ or $2\bmod3$ the minimizing positive offsets are uniquely determined. Their deficit from all threes is zero or one. This covers these two residues.

## 4. Second direction

It remains to treat $r_0\equiv1\bmod3$. For $a=3,4$ this gives $r_0=1$, handled by a parameter just below 1. For $a\ge5$ put $k=\lfloor a/2\rfloor$ and $c=a+2d$. Choose $t\in[0,1)$ with $ct$ integral and
$$
                      \alpha=\{dt\}=(k+2d)/c .
$$
This is possible since $\gcd(c,d)=1$. We have $1/2<\alpha<1$ and $\{at\}=2-2\alpha$. The four prices now have the form
$$
        p+if+\delta_i,\qquad (\delta_0,\ldots,\delta_3)=(0,1,2,2),
        \qquad pd-fa=k .
$$
Again use the open interval immediately to the right.

The total price is $pL+fr+r-n_3$. Its fixed-length minimum is $pL+fr+r-\lfloor r/3\rfloor$. At a step shortening the length this increases by at least $\lfloor2a/3\rfloor-k>0$ for $a\ge5$. The last inequality follows directly at $a=5$ and from $2a/3\ge a/2+1$ for $a\ge6$. Therefore we again use $L_0$, now with $\lfloor r_0/3\rfloor$ threes. The remaining offset is one, giving uniqueness.

## 5. Real weights and the factorial consequence

It remains to consider $a/d$ irrational. Then $V$ determines $L$ and $r$ uniquely. The first and second price patterns above can both be realized because the fractional parts $(\{at\},\{dt\})$ are dense in the unit square. Indeed one may fix $\{dt\}$ and use the density of multiples of $a/d$ modulo one to vary the other coordinate. Each pattern occurs on an open set of fractional parts by increasing the first coordinate slightly in the constructions. The fixed-length arguments suffice without any comparison between lengths.

Consequently the [floor separation result for powers](FLOOR_SEPARATION.md#1-setting-and-conclusions) applies also to four positive initial positions in arithmetic progression. Take the interval giving a unique minimum at the least omitted weight. With multiple representations the strict comparison in that test follows automatically after avoiding breakpoints. For a single representation use the negative parameter there. The factorial consequence uses the same external height input and thin initial groups. It leaves arbitrary distributions of positions without this initial structure open.

## Checks

Run `python -B -S -O experiments/four_progression_controls.py`. The [script](../experiments/four_progression_controls.py) checks 2,467 coprime progressions with $1\le a\le80$ and $1\le d\le50$. It computes optimal partition counts by dynamic programming through ten times the largest weight, covering 1,233,399 positive representable targets. Of these, 284,036 are tied under the first tested direction and separated by the second. The script also checks all 22 intervals in the counterexample.
