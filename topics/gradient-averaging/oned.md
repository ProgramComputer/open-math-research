# A common improving average on the line for steps at most two

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). ProgramComputer with OpenAI Codex, 25 December 2026. [Independent agent-assisted review](scalar-review.md). No priority claim or Lean or Rocq verification.

Use [the normalized model](summary.md). The [anonymous release, §15, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19) discusses a scalar variant of its unrestricted objective-gap question. Write $U$ for the worst endpoint gap over all finite dimensions, $U_1$ for that on the line and $B=1/(2+4\sum_i h_i)$ for the Huber benchmark. The release uses twice these gaps.

For a scalar run write $g=f'$, $g_i=g(x_i)$, $y_i=x_i-g_i$, $u_i=f(x_i)-g_i^2/2$ and $a_i=g_N(x_i-x_N)$. The number $a_i$ is the directional derivative from the last iterate toward $x_i$. We want a fixed convex combination of earlier points that gives a strictly negative derivative on **every** scalar maximizer at once.

## Why a common direction matters

Consider $h=(2,3/2)$. Reflect the line if necessary so that a run with positive final gap has $x_2>0$. Then $p=g_2>0$. For $0<h_i\le2$, $|x_{i+1}|\le |x_i|$ since $0\le f'(x)/x\le1$ away from zero. Thus $|x_1|\le1$. If $x_1<0$, then $x_2\le |x_1|/2\le1/2$ and $2f_2\le1/4$. If $x_1>0$, then $g_1\ge p$ and $x_2\le1-3p/2$. Interpolation at zero gives $2f_2\le 2p x_2-p^2\le 2p-4p^2\le1/4$.

Two trajectories attain $2U_1=1/4>2B=1/8$.

| Derivative at $t$ | Iterates | $(a_0,a_1)$ |
| --- | --- | --- |
| $\min(t,1/4)$ | $(-1,1,5/8)$ | $(-13,3)/32$ |
| $t$ | $(1,-1,1/2)$ | $(8,-24)/32$ |

Each earlier point alone fails on one trajectory. Both sums $a_0+a_1$ are negative. This example comes from the [independent hand tests](scalar-review.md#independent-hand-tests).

## Statement

**Theorem.** Suppose $0<h_i\le2$ for all $i$ and $U_1>B$. Set $P=\sqrt{2U_1}$. Some step exceeds one. Let $m$ be the last index with $h_m\ge1$, $T=\sum_{i>m}h_i$ and $K=(2+T)P$. Every scalar run attaining $U_1$ satisfies

$$
K a_0+a_m<0.
$$

Consequently, for all sufficiently small fixed $\epsilon>0$, the average

$$
(1-\epsilon)x_N+\epsilon\frac{K x_0+x_m}{1+K}
$$

strictly improves the worst scalar gap. If $m=0$ the two earlier labels coincide. Section 6 excludes even mixtures of scalar maximizers as obstructions in unrestricted dimension. It leaves open the possibility of other maximizing data.

## Proof

First consider a single scalar trajectory with positive last gap, temporarily allowing arbitrary positive steps. Reflect the line so $p=g_N>0$, which preserves each $a_i$. A zero gradient would make the rest of the run stationary at a minimizer. Thus all visited gradients are nonzero and have the signs of their positions. Both $f'(x)$ and $x-f'(x)$ are nondecreasing in $x$. A unit descent step at $x_N$ and smoothness at zero give $p^2\le2f_N\le x_N^2$.

If all $a_i\ge0$, then $x_i\ge x_N$ and $g_i\ge p$ for every $i$. Interpolation with the minimizer gives

$$
f_N\le p x_N-p^2/2\le p-(1/2+\textstyle\sum_i h_i)p^2\le B.
$$

Thus each scalar trajectory above the benchmark has an improving direction. To make the direction uniform, we now impose the step cap and solve the scalar problem backward for each sequence of signs. Two facts will narrow the choice of direction. A run with multiple crossings cannot be optimal if a step of length at least one follows its last crossing. A run with an even positive number of crossings can be optimal only when $x_N=g_N$.

### 1. A sharp reverse recurrence

Orient the line so $p=g_N>0$. Put $Y=x_N-p\ge0$. The gap satisfies

$$
2f(x_N)\le p^2+2pY.
$$

All magnitudes $|x_i|$ are nonincreasing in forward time because $0\le g(x)/x\le1$ and $0<h_i\le2$. No visited gradient vanishes. Call step $i$ a crossing if $x_i x_{i+1}<0$ and a stay otherwise. Crossings require $h_i>1$.

Prescribe the sign pattern, $p$ and $Y$. We seek the smallest starting distance that can realize these data. A smaller required distance lets us dilate the run further at unit starting radius. At a current site in reverse time let $G$ and $R$ be the magnitudes of the gradient $g_i$ and residual $y_i$ at that site. Let $O$ be the residual magnitude at the next future visit on the opposite side, or zero if there is none. Set $W=G+R+O$. Start at $(G,R,O)=(p,Y,0)$. The variable $O$ remembers the residual constraint that becomes active when we change sides. It suffices to consider the following transitions, with all entries on the right evaluated before the update.

| Step of length $h$ | New $(G,R,O)$ |
| --- | --- |
| Stay on a gradient plateau | $(G,R+hG,O)$ |
| Stay on a quadratic piece, $h<1$ | $(G/(1-h),R,O)$ |
| Cross, $h>1$ | $(W/(h-1),O,R)$ |

To prove this, first consider an actual preceding gradient and residual with magnitudes $G',R'$. On a stay, monotonicity gives $G'\ge G$, $R'\ge R$ and the update gives $R'=G+R+(h-1)G'$. For $h<1$ this restricts $G'$ to $[G,G/(1-h)]$. On a crossing, $R'\ge O$ and $(h-1)G'=G+R+R'$. Thus minimizing a nonnegative linear cost $aG'+bR'+cO'$ with $a,b>0$ chooses $R'=O$ on a crossing, $G'=G$ on a stay with $h\ge1$, and an endpoint of the allowed interval on a shorter stay. At a tie the entire interval is available.

Start from the cost $|x_0|$ with coefficients $(a,b,c)=(1,1,0)$ and eliminate the steps in chronological order. Substitution gives

| Step of length $h$ | New $(a,b,c)$ |
| --- | --- |
| Plateau stay | $(a+hb,b,c)$ |
| Quadratic stay, $h<1$ | $(a/(1-h),b,c)$ |
| Crossing with $q=h-1$ | $(a/q,a/q+c,a/q+b)$ |

Choose the smaller first coefficient on each stay. These choices are independent of the data to which the cost is applied. At the end write $A=a$, $C=b$. Every actual run has starting distance at least $A p+C Y$. The coefficients $a,b$ stay positive and $c$ stays nonnegative.

So far we have a lower bound, since local choices need not in general extend to a whole trajectory. Here the minimizing choices are jointly realizable. Each earlier visit has magnitude at least that of every later visit. For a crossing its new gradient $W/(h-1)$ is at least $G+R$ because $h\le2$. It therefore dominates all later gradient magnitudes, and its residual equals that on the nearest later visit of the same sign, or zero. On a stay both magnitudes dominate those of the immediately following visit. Thus on each side the gradient magnitudes and residual magnitudes increase weakly with distance. Equal positions force equal gradients, since the two ordered magnitudes sum to the distance. Interpolate the derivative linearly between prescribed points including the origin and extend it constantly beyond the outermost points. On $[0,x_N]$ prescribe $g(x)=\min(x,p)$, which is compatible because no positive point has smaller magnitude than $x_N$. The derivative is nondecreasing and $1$-Lipschitz. Its integral realizes the run with $2f(x_N)=p^2+2pY$.

In particular every maximizing scalar run uses cost-minimizing reverse choices and has $|x_0|=A p+C Y=1$. Otherwise the construction followed by dilation to starting distance one gives a strictly larger gap. It also attains the displayed bound on $f(x_N)$. The cost inequalities telescope, so a strict loss at any one step precludes equality. At a tie one can choose either extreme to compare scores of sign patterns. This does not exclude an interior choice on an actual optimizer.

### 2. Comparing coefficient pairs

For a positive linear form $Z=A p+C Y$ define

$$
F(Z)=C(2A-C)=C^2+2C(A-C).
$$

For $A\ge C>0$,

$$
Z^2-F(Z)(p^2+2pY)=((A-C)p-CY)^2.
$$

The maximum of $p^2+2pY$ under $Z\le1$, $p>0$, $Y\ge0$ is therefore $1/F(Z)$, attained at $p=1/(2A-C)$ and $Y=(A-C)p/C$. When $A\le C$, we have $Z\ge A(p+Y)$, and the maximum is $1/A^2$, attained only for $Y=0$, $p=1/A$. For a pair with $A\ge C$, the expression $F$ increases with both the coefficient $C$ and the difference $A-C$.

A pattern with exactly one crossing of length $1+q$, preceded by total step length $S$ and followed by total length $V$, has optimal normalized score $2f(x_N)$ equal to

$$
\frac{q^2}{(1+S)^2(1+2V)}.
$$

Indeed before the crossing $a\ge b=1$ and $c=0$, so the plateau choice is strictly better than the quadratic one at every short stay. Right after the crossing $a=b=(1+S)/q$, and $a\ge b$ continues to hold. In particular $g_j=p$ throughout the final positive run. The final cost is $(1+S)((1+V)p+Y)/q$.

### 3. No long stay after multiple crossings

Suppose the last crossing is followed by stays of total length $\sigma$, including a step of length at least one. Use the cost-minimizing reverse choices in §1. At the last crossing the reverse state is $(a'p,b'p+Y,0)$ with $a'\ge1$, $b'\ge1$, $a'+b'\ge1+\sigma$. A plateau stay adds at least its length to $b'$, while a quadratic stay adds at least its length to $a'$. The long stay must use the plateau choice.

Just after reversing that crossing, with $q=h-1$, the state is

$$
\left(\frac{(a'+b')p+Y}{q},0,b'p+Y\right).
$$

From now on every component has nonnegative coefficients, with the $p$ coefficient at least the $Y$ coefficient. The $Y$ coefficient of $G$ is at least one, and so is that of $R+O$. These facts persist under all three reverse transitions. At this first reversed crossing the $Y$ coefficient of $W$ is at least two and the difference of its coefficients is $(a'+b'-1)/q+b'-1\ge\sigma$. Thus

$$
F(W)\ge4+4\sigma>1+2(\sigma+h).
$$

Every further reversed stay increases $W$ by $hG$ or $hG/(1-h)$. Every further reversed crossing increases $W$ by $(1/q-1)G+(R+O)/q$. These increments have nonnegative coefficient difference. Their $Y$ coefficient is at least $h$ for a stay and at least one for a crossing. Increasing $C$ by $t$ without decreasing $A-C$ increases $F$ by at least $2Ct+t^2$. Since the old $Y$ coefficient of $W$ is at least two, each stay increases $F(W)$ by at least $4h$ and each crossing by at least $5$. Both increments exceed twice the respective step length.

If there are at least two crossings, consider the time just before reversing the earliest chronological crossing. Let $V$ be the sum of all step lengths chronologically after that crossing and $S$ the sum before it. The estimates above imply $F(W)>1+2V$. With $q=h-1$ at that earliest crossing, the remaining reverse updates give $1\ge |x_0|\ge (1+S)W/q$. Hence this pattern yields

$$
2f(x_N)\le\frac{q^2}{(1+S)^2 F(W)}<\frac{q^2}{(1+S)^2(1+2V)}.
$$

The right side is attained by keeping only the earliest crossing. A maximizing pattern with multiple crossings therefore crosses at the last step of length at least one.

### 4. Even positive crossing count forces a quadratic endpoint

Write the number of crossings as $1+r$ with $r$ odd and positive. In the forward coefficient recurrence from §1, suppose the first crossing has length $1+q$ and is preceded by stays of total length $S$. Put $d=q/(1+S)\in(0,1]$. Normalize the subsequent cost coefficients as $(x,y,z)=d(a,b,c)$. Immediately after the first crossing they are $(1,1,1+d)$. A stay increases $x$ to $x'$ with

$$
x'-x=h\min(y,x').
$$

This follows from the two stay options and holds also for $h\ge1$. A crossing increases $x$ weakly to $x'=x/(h-1)$ and sets $(y',z')=(x'+z,x'+y)$. In particular $x,y,z\ge1$. Write $V$ for the total length of stays after the first crossing. The final coefficients satisfy

$$
x\ge1+V,\qquad y\ge r+1+d.
$$

Alternating the updates of $y$ and $z$ through the odd number $r$ of remaining crossings gives $y=1+d+\sum_{j=1}^r x'_j$ where $x'_j$ is the first coefficient just after remaining crossing number $j$. This proves the second bound.

If $x\le y$ then §2 gives $Y=0$ at the optimum, as desired. Suppose $x>y$ and set $J=y(2x-y)$. The pattern's best normalized score is $d^2/J$. We show it is strictly beaten either by the one-crossing pattern keeping only the first crossing or by the benchmark. It suffices to establish either inequality

$$
J>1+2V+4r,\qquad J>d^2(4r+3+2V)+2d.
$$

Indeed the first right side bounds $1+2\sum_{i>j}h_i$ where $j$ is the first crossing. The second bounds $d^2(1+2\sum_i h_i)$ since $S\le1/d-1$.

We split at $d=3/4$ so that the single-crossing comparison works uniformly above the split and the benchmark comparison works below it. For $r\ge3$, using $x\ge y$ gives

$$
J\ge 2x-1+(y-1)^2\ge 1+2V+(r+d)^2.
$$

If $d\ge3/4$ then $(r+d)^2>4r$. Otherwise $1+r^2>(9/16)(4r+3)+3/2$ for all $r\ge3$, which gives the second comparison. The difference is $1/16$ at $r=3$ and increases thereafter.

For $r=1$ let $w\ge1$ be the normalized first coefficient immediately after the second crossing, so $y=w+1+d$ remains fixed thereafter. The stays between crossings have total length at most $w-1$. A subsequent stay from $v$ to $v'$ has length $(v'-v)/\min(y,v')$, which is bounded by the integral of $1/\min(y,s)$ over $[v,v']$. Thus

$$
V\le w-1+\log(y/w)+(x-y)/y.
$$

Here $y/w\le3$ and $\log 3<5/4$ by the first three terms of the exponential series. If $d\ge3/4$ then

$$
J-(5+2V)\ge y^2-3-2w-2\log(y/w)> (w+7/4)^2-3-2w-5/2>0
$$

for $w\ge1$. The final lower bound is $1/16$ at $w=1$ and increases thereafter. The discarded coefficient of $x-y$ is $2(y-1/y)>0$. If $d\le3/4$, use $V\le x-1$ and $x\ge y\ge2+d$. Then

$$
J-d^2(7+2V)-2d\ge y^2-d^2(5+2y)-2d\ge4+2d-8d^2-2d^3>0.
$$

The last polynomial is concave on $[0,3/4]$ with endpoint values $4$ and $5/32$. This exhausts all cases. Therefore every even positive crossing count at an optimum requires $Y=0$.

### 5. One separating average

A run with no crossings has gap at most $B$ by the initial scalar argument. Suppose $U_1>B$. Some step must exceed one, so $m$ exists. Put $K=(2+T)P$. Each maximizing run belongs to one of the following cases.

* If $x_0=1$, the number of crossings is positive and even. By §§3–4 the run crosses at $m$ and $p=x_N=P$. The positive tail gives $x_{m+1}\ge (1+T)P$, and hence $x_m\le-(1+T)P$ by the magnitude bound. Thus

$$
K a_0+a_m\le (2+T)P^2(1-P)-(2+T)P^2<0.
$$

* If $x_0=-1$ and the run crosses at $m$, then both $a_0$ and $a_m$ are negative.
* If $x_0=-1$ and the run does not cross at $m$, §3 forces just one crossing. Section 2 gives $g_i=p$ for all $i\ge m$, so

$$
K a_0+a_m\le -(2+T)Pp(1+x_N)+(2+T)p^2<0
$$

because $0<p\le P$.

This proves the separating inequality. Set $z=(K x_0+x_m)/(1+K)$. The scalar data with $|x_0|\le1$ form a compact set. Indeed the derivatives on $[-1,1]$ have a common Lipschitz constant and bound. Arzelà–Ascoli gives convergent subsequences. Their uniform limits extend by constants beyond $[-1,1]$, and the iterates and integrated values depend continuously on the derivative and starting point.

Thus $g_N(z-x_N)$ is bounded strictly below zero uniformly on the maximizing set and on some neighborhood of it. Smoothness gives a remainder at most $2\epsilon^2$ for the move to $(1-\epsilon)x_N+\epsilon z$, so sufficiently small $\epsilon>0$ gives a uniform improvement on that neighborhood. On its compact complement the existing gap margin absorbs a perturbation of at most $2\epsilon+2\epsilon^2$, as $|g_N|\le1$ and $|z-x_N|\le2$. This proves the theorem.

### 6. Mixtures and the unrestricted problem

For positive weights $t_j$ summing to one and scalar objectives $f_j$ with zero minimizer and minimum, use the orthogonal sum

$$
F(z)=\sum_j t_j f_j(z_j/\sqrt{t_j}),\qquad z_{i,j}=\sqrt{t_j} x_i^{(j)}.
$$

Positions and gradients scale by $\sqrt{t_j}$ and function values by $t_j$. The sum has gradient Lipschitz constant at most one, follows the prescribed updates and realizes the convex combination of the scalar Gram data and function values.

Suppose $U>B$. If $U=U_1$, the strict inequality $K a_0+a_m<0$ persists on every convex mixture of maximizing scalar data by linearity in the Gram matrix. If $U>U_1$, even the Gram entries of such a mixture preclude a gap of $U$. Indeed every maximizing scalar run saturates the endpoint bound in §1, so the mixture satisfies

$$
f_N\le\langle g_N,x_N\rangle-\Vert g_N\Vert^2/2=U_1.
$$

Thus no such mixture is an [obstruction](summary.md#lemma-1-fixed-averages-and-one-adversarial-trajectory). In particular, any separable maximizer in orthonormal coordinates would have this form. A starting component of absolute size $s_j>0$ contributes at most $s_j^2 U_1$ by dilation and a zero starting component stays fixed. Equality at $U>0$ forces $U=U_1$, $\sum_j s_j^2=1$ and equality in every nonzero component.

This conclusion concerns positive steps at most two. Larger steps can increase the magnitude, so a reverse crossing need not dominate all later gradients. Unrestricted maximizers can also fall outside the convex hull of the scalar data. Neither problem is resolved here.

### Finite regression checks

Run [`python3 -B check_oned.py 6`](check_oned.py) in this folder with the Python standard library. For every length from one through six and every schedule over the grid $\lbrace 1/4,3/4,1,3/2,2\rbrace$, the check enumerates all eligible sign patterns. It compares the forward coefficients against all extreme reverse choices, realizes each optimizing derivative with rational data, checks ordering and all updates, and checks the strict comparisons in §§3–4. For every optimizer above the benchmark it tests the separating inequality exactly by squaring after sign checks.

The run on 25 December 2026 ended with `6 [19530, 137256, 597870, 4695, 4725]`. The counts are cumulative schedules, sign patterns, extreme reverse choices, schedules above the benchmark, and winning sign patterns on such schedules. This checks the finite examples and algebra. It is not an independent derivation of the continuous sign reduction.
