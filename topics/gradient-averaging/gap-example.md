# An exact dimension separation for the objective gap after three steps

Partial result for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). This is a special case of the dimension-free gap converse, together with a distinction between the scalar and higher-dimensional problems. It makes no priority claim. It leaves the all-schedule question open. [Independent agent-assisted review](history-review.md#three-step-reconstruction) passed. No Lean or Rocq proof is claimed.

## Statement

Normalize $L=D=1$, translate a minimizer to zero, and subtract its value. For a convex differentiable function with $1$-Lipschitz gradient on the full Euclidean space, let $g_i=\nabla f(x_i)$ and $x_{i+1}=x_i-h_i g_i$, starting at $\Vert x_0\Vert \le1$. Fix

$$
(h_0,h_1,h_2)=(9/5,19/10,6/5),\qquad z=(x_1+9x_3)/10.
$$

Write $W_d(p)$ for the supremum of $f(p)$ over the instances in dimension $d$, for each fixed output rule $p$. Use $d=\infty$ to mean the supremum over all finite dimensions. The following inequalities hold.

* In dimension one, $W_1(x_3)=5/108$, the Huber benchmark. Every fixed convex average other than $x_3$ has a strictly larger worst gap.
* In every dimension $d\ge2$, including $d=\infty$,

$$
W_d(z)\le\frac7{125}<\frac{119}{2000}\le W_d(x_3).
$$

Thus the benefit of averaging can depend on dimension for the objective gap. Both conclusions accord with the converse when the comparison uses the **actual endpoint supremum in the same dimension**.

A second point concerns the proposed test in issue 693. Let $V$ be the unrestricted-dimensional endpoint supremum with the added conditions $\langle g_3,x_i-x_3\rangle\ge0$ for $i=0,1,2$. Then

$$
\frac5{108}<\frac{951}{20000}\le V\le\frac7{125}<W_\infty(x_3).
$$

In particular a trajectory defeating every average on its own and exceeding the scalar optimum need not be globally extremal. A proof using this test must distinguish $V$ from the unrestricted endpoint supremum.

For context, the benchmark and its one-instance obstruction come from Alan Luner and Benjamin Grimmer, [*On Averaging and Extrapolation for Gradient Descent*, Lemma 3.1 and Theorem 3.1, arXiv v4, pp. 8 and 11](https://arxiv.org/pdf/2402.12493v4#page=8), [journal DOI](https://doi.org/10.1287/moor.2024.0449). The dimension-free comparison is the objective-gap part of Anonymous, [*When averaging beats the last gradient iterate*, v0.1.0-candidate, 20 December 2026, §15, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). Its §14 discusses a different dimension effect for the gradient norm. The argument below uses only elementary inequalities and gives the certificate explicitly.

Logan Bell established [three-step planar versus scalar terminal objective gaps](https://github.com/epicycloids/gradient-descent-dimension-gaps/blob/71c2c8f0df51c2a57cfab36d46558146535f7e86/notes/three-step-dimension-gaps/three-step-dimension-gaps.tex#L23-L41) on cubes around $(9/5,249/100,123/100)$ and [extended the separation to all longer horizons](https://github.com/epicycloids/gradient-descent-dimension-gaps/blob/71c2c8f0df51c2a57cfab36d46558146535f7e86/notes/all-horizon-dimension-gaps/all-horizon-dimension-gaps.tex#L28-L40). The point here is whether one fixed convex average of the visited points can improve the worst objective gap. The answer differs between the line and every dimension at least two for the schedule above.

## 1. The scalar optimum

The step sum is $49/10$. Starting at $1$, the function with value zero at zero and derivative $\min(x,5/54)$ has constant derivative $5/54$ on the trajectory and gives $f(x_3)=5/108$. It is strictly increasing over the interval of visited points, and all earlier visits are strictly to the right of $x_3$. This proves the lower bound and the strict increase for every other average.

In one dimension $0\le f'(x)/x\le1$ for $x\ne0$. The step lengths are at most two, so magnitudes cannot increase. An iterate hitting zero stays there. A crossing at step $i$ lands with magnitude at most $(h_i-1)|g_i|$. Both $x\mapsto f'(x)$ and $x\mapsto x-f'(x)$ are nondecreasing.

For any suffix with no crossing, start magnitude $R$ and step sum $T$, orient the line toward its endpoint and put $p=|g_3|$. Every gradient on the suffix has magnitude at least $p$, so $|x_3|\le R-Tp$. Integrating the pointwise derivative bound $\min(s,p)$ from zero to $|x_3|$ gives

$$
f(x_3)\le p|x_3|-p^2/2\le pR-(T+1/2)p^2\le R^2/(2+4T).
$$

With no crossing this proves the desired upper bound. A last-step crossing gives $|x_3|\le1/5$, hence $f(x_3)\le1/50$. The remaining patterns have the following bounds.

1. With only a step-zero crossing, $|x_1|\le4/5$. The suffix bound with $T=31/10$ gives $2/45$.
2. With only a step-one crossing, orient the start positively. Then $g_1\le\min(g_0,1-9g_0/5)\le5/14$. Thus $|x_2|\le9/28$ and the suffix bound gives $(9/28)^2/(2+24/5)$.
3. With crossings at zero and one followed by a stay, orient so $x_0,x_2,x_3>0$. Write $y_i=x_i-g_i$. Monotonicity of the residual map gives $y_0\ge y_2\ge x_3$, where the second inequality uses $h_2\ge1$. Hence $|x_1|=4x_0/5-9y_0/5\le4/5-9x_3/5$. Now $x_3\le x_2\le9|x_1|/10$ gives $x_3\le36/131$ and the gap is at most $(36/131)^2/2$.

All crossing bounds are below $5/108$.

## 2. A two-dimensional endpoint instance

For a compact convex set $C$ containing zero, put

$$
f_C(x)=\max_{v\in C}\lbrace \langle x,v\rangle-\Vert v\Vert ^2/2\rbrace .
$$

The function is convex, nonnegative and zero at zero. The unique maximizing vector is the closest point $P_C(x)$ of $C$ to $x$. The condition $g=P_C(x)$ is equivalent to $\langle v-g,x-g\rangle\le0$ for all $v\in C$, by minimizing squared distance on segments. Applying this inequality at two inputs and adding gives $\Vert P_C(x)-P_C(w)\Vert ^2\le\langle P_C(x)-P_C(w),x-w\rangle$, so $P_C$ is nonexpansive. Using the maximizing vector at $x$ as a test at $w$ and conversely bounds the linearization error between zero and $\Vert x-w\Vert ^2$. Hence $\nabla f_C=P_C$. To check a proposed gradient at a point it suffices to maximize $v\cdot y$, $y=x-g$, over the vertices of $C$.

Set

$$
x_0=g_0=(1,0),\qquad g_1=(-1/2,7/20),\qquad k=(1/10,-3/20), \qquad C=\mathrm{conv}\lbrace 0,g_0,g_1,k\rbrace .
$$

Prescribe $g_2=g_3=k$. The updates yield $x_1=(-4/5,0)$, $x_2=(3/20,-133/200)$ and $x_3=(3/100,-97/200)$. For $y_i=x_i-g_i$, the rows of the following matrix give $4000$ times the products against $g_0,g_1,k$.

| $i$ | $g_0$ | $g_1$ | $k$ |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 1 | $-1200$ | 110 | 90 |
| 2 | 200 | $-821$ | 329 |
| 3 | $-280$ | $-329$ | 173 |

In each row the prescribed gradient attains the maximum, including comparison with zero. Thus $f_C(x_3)=173/4000+\Vert k\Vert ^2/2=119/2000$. The example embeds into every higher dimension by ignoring the extra coordinates.

## 3. A uniform upper certificate for the fixed average

Put $d=x_1-x_3=(19g_1+12g_2)/10$ in this section, and $k=g_3$. Smoothness gives

$$
f(z)\le f_3+\langle k,d\rangle/10+\Vert d\Vert ^2/200.
$$

We bound the right side by $7\Vert x_0\Vert ^2/125$. This will also bound $V$ because $\langle k,d\rangle\ge0$ in its defining constraints.

For the four sites and the minimizer, write $u_i=f_i-\Vert g_i\Vert ^2/2$, $y_i=x_i-g_i$ and $I_{ij}=u_i-u_j-\langle g_j,y_i-y_j\rangle$. The inequality $I_{ij}\ge0$ follows by subtracting the supporting affine function at $x_j$ from $f$ and applying one unit descent step to the resulting nonnegative function at $x_i$. In particular this proof imposes no dimension or interpolation sufficiency requirement.

Use the nonnegative multiplier array $\lambda$, whose rows are indexed by $0,1,2,3,\star$ and columns by $0,1,2,3$.

| $250\lambda$ | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| 0 | 0 | 20 | 14 | 20 |
| 1 | 0 | 0 | 9 | 72 |
| 2 | 3 | 0 | 0 | 127 |
| 3 | 0 | 0 | 61 | 0 |
| $\star$ | 51 | 61 | 46 | 92 |

The incoming total minus outgoing total is one at site $3$, zero at each earlier site, and minus one at $\star$. Thus all sampled values cancel in the next identity. For $b=(x_0,g_0,g_1,g_2,k)$, expansion gives

$$
\frac7{125}\Vert x_0\Vert ^2-f_3-\frac1{10}\langle k,d\rangle-\frac1{200}\Vert d\Vert ^2 -\sum_{ij}\lambda_{ij} I_{ij} =\frac1{20000}\sum_{a,b'} M_{a b'}\langle b_a,b_{b'}\rangle,
$$

where the indices of $M$ follow the order in $b$.

| $M$ | $x_0$ | $g_0$ | $g_1$ | $g_2$ | $k$ |
| --- | --- | --- | --- | --- | --- |
| $x_0$ | 1120 | $-2040$ | $-2440$ | $-1840$ | $-3680$ |
| $g_0$ | $-2040$ | 3888 | 4804 | 3640 | 7264 |
| $g_1$ | $-2440$ | 4804 | 6119 | 4656 | 9204 |
| $g_2$ | $-1840$ | 3640 | 4656 | 4400 | 6208 |
| $k$ | $-3680$ | 7264 | 9204 | 6208 | 14880 |

One way to check the expansion is to replace $-f_3-\sum\lambda_{ij} I_{ij}$ by $-\Vert k\Vert ^2/2+\sum\lambda_{ij}\langle g_j,y_i-y_j\rangle$ using the balances. The leading principal minors of $M$ are

$$
1120,\quad192960,\quad10080320,\quad8620375040,\quad1942370140160.
$$

They are positive, so the quadratic is nonnegative coordinate by coordinate. Restoring the nonnegative interpolation terms proves the upper bound.

## 4. Why the scalar benchmark cannot replace the endpoint supremum

Use the same construction $f_C$ as in §2. The table gives the Gram matrix of $x_0,g_0,g_1,k$ after multiplication by $10000$.

| $10000$ times the Gram matrix | $x_0$ | $g_0$ | $g_1$ | $k$ |
| --- | --- | --- | --- | --- |
| $x_0$ | 10000 | 3122 | $-373$ | 832 |
| $g_0$ | 3122 | 2440 | $-1049$ | 157 |
| $g_1$ | $-373$ | $-1049$ | 877 | $-81$ |
| $k$ | 832 | 157 | $-81$ | 134 |

Before division by $10000$ its leading principal minors are $10000,14653116,3950431560,32438800929$, so these vectors exist. Use $C=\mathrm{conv}\lbrace 0,g_0,g_1,k\rbrace$ and $g_2=g_3=k$. The prescribed updates give the following products of $y_i$ against $g_0,g_1,k$, in units of $1/100000$.

| $i$ | $g_0$ | $g_1$ | $k$ |
| --- | --- | --- | --- |
| 0 | 6820 | 6760 | 6750 |
| 1 | $-2210$ | 6382 | 6304 |
| 2 | 5661 | $-701$ | 5693 |
| 3 | 3777 | 271 | 4085 |

The assigned gradients attain the positive row maxima. The same Gram matrix gives

$$
(\langle k,x_i-x_3\rangle)_{i=0}^2=(2895,69,1608)/100000,\qquad f_C(x_3)=(4085+670)/100000=951/20000.
$$

Every earlier point lies strictly above the supporting plane level at $x_3$ in direction $k$. Thus every nontrivial average has strictly larger value on this instance. The uniform certificate in §3 and the larger unrestricted endpoint instance in §2 show exactly why this particular adversary fails to disprove the general converse.

## 5. A sufficient certificate for other schedules

The useful feature of §3 is that the certificate uses the original endpoint interpolation data alone. For a fixed convex combination $p$ of earlier points and $d=p-x_N$, one can seek nonnegative interpolation multipliers and constants $c$ and $0<\epsilon\le1$ with

$$
c\Vert x_0\Vert ^2-f_N-\epsilon\langle g_N,d\rangle-\epsilon^2\Vert d\Vert ^2/2-\sum_{ij}\lambda_{ij}I_{ij}\ge0.
$$

Here the values must cancel and the remaining quadratic must be positive semidefinite. An attainable endpoint gap strictly larger than $c$ then proves improvement by the fixed average $x_N+\epsilon d$. In the example the successful direction uses $p=x_1$, away from the last edge. The positive linear term in the upper estimate can charge instances whose average is worse, while lowering the estimate on the large-gap adversary with negative $\langle g_N,d\rangle$. This suffices without finding the exact unrestricted endpoint optimum or formally realizing every interpolable table.

Run `python3 check_gap_example.py` in this folder with the Python standard library to reproduce the rational matrix identity, positive minors, both projection tests, strict suffix margins and scalar arithmetic. This arithmetic check does not verify the analytic reductions in a proof assistant.
