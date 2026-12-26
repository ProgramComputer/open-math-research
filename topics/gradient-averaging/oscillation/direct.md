# Explicit averages and an endpoint lower witness for steps from one to two

Partial result for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). [Independent review and another interpolation proof](direct-review.md). No priority or formal verification claim. This argument is self-contained apart from the standard finite smooth convex interpolation theorem. It uses no optimality conditions or dual multipliers.

## The result

Normalize the Lipschitz constant and initial radius to one. Set the minimizing point, value and gradient to zero. Let $1\le h_i\le2$ for $0\le i<N$, $s_j=\sum_{i<j}h_i$, $S=s_N$ and $U$ be the worst last gap over all finite dimensions. Put $p_j=\prod_{i<j}(h_i-1)$ and $p_0=1$.

**Theorem.** Suppose $S\ge128$. Let $m_0$ and $m_1$ be the positive roots

$$
m_0^2=S+m_0,\qquad m_1^2=(1+1/20000)S+m_1.
$$

If $U\ge1/(2m_1^2)$, a fixed convex average has strictly smaller worst gap than $U$.

More precisely let $r$ be the first index with $s_r\ge15 S/16$.

* If $p_r\ge97/100$, an explicit instance in dimension $r$ gives $U>1/(2m_0^2)$. In this case an explicit fixed average improves the endpoint unconditionally. This part works for every $S\ge8$.
* If $p_r<97/100$, a second fixed average has worst gap strictly less than $1/(2m_1^2)$.

Thus any obstruction in this step range for $S\ge128$ must satisfy $1/(2U)>m_1^2$, whether or not a zero-diagonal dual certificate exists. This leaves the interval between the Huber benchmark $1/(2+4S)$ and $1/(2m_1^2)$ unresolved. For any $S$ the first average below improves the endpoint whenever $U>1/(2m_0^2)$.

The two alternatives distinguish how much a quadratic gradient would decay over the first part of the schedule. When the product stays large, alternating large gradients enable a difficult instance. A single change from oscillation to a constant gradient need not satisfy interpolation. We combine changes at different times in orthogonal coordinates, so every potentially negative interpolation slack is outweighed by a positive one. When the product is small, squared gradient norms supply an additional term in the distance estimate, which we convert to explicit averaging weights.

## 1. The upper-bound mechanism

Use $x_{i+1}=x_i-h_i g_i$ with $g_i=\nabla f(x_i)$. Write $y_i=x_i-g_i$ and $u_i=f(x_i)-\Vert g_i\Vert ^2/2$. The standard smooth convex interpolation inequalities are

$$
I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)\ge0,
$$

including the zero minimizer. Their sufficiency is [Taylor, Hendrickx and Glineur, Theorem 4](https://arxiv.org/pdf/1502.05666v6#page=10) in the smooth convex specialization, [journal DOI](https://doi.org/10.1007/s10107-016-1009-3).

Suppose fixed $c>0$ and $w_i\ge0$ satisfy

$$
\Vert x_0\Vert ^2\ge c\Vert x_N\Vert ^2+2\sum_{i<N}w_i u_i.\tag{1}
$$

Write $A=\sum w_i>0$ and let $M$ be the positive solution of $M^2=A+\sqrt c M$. Put $q=\sqrt c/M$. Use the output

$$
Z=q x_N+\frac1{M^2}\sum_{i<N}w_i y_i.\tag{2}
$$

The coefficients are nonnegative and sum to one. Each $y_i=(1-1/h_i)x_i+x_{i+1}/h_i$ belongs to its iterate segment. Consequently (2) specifies a fixed convex average of visits.

For any vector $b$, smoothness gives $f(y_i+b)\le u_i+\Vert b\Vert ^2/2$. The same bound holds at the minimizer with $u_\star=y_\star=0$. Use convexity with weights $w_i/M^2$ and $q$ on these shifted sites and choose $b=q x_N$. Then

$$
f(Z)\le\frac1{M^2}\sum_{i<N}w_i u_i+\frac{q^2}2\Vert x_N\Vert ^2
\le\frac{\Vert x_0\Vert ^2}{2M^2}.
$$

In particular, write $G_i=\Vert g_i\Vert ^2$, $\rho_i=h_i(2-h_i)$. Interpolation against the minimizer yields $g_i\cdot y_i\ge u_i$, so

$$
\Vert x_i\Vert ^2-\Vert x_{i+1}\Vert ^2=2h_i g_i\cdot y_i+\rho_i G_i\ge2h_i u_i+\rho_i G_i.\tag{3}
$$

The **first average** uses (2) with $c=1$, $w_i=h_i$ and $M=m_0$, by summing (3). This choice is valid for all $S$.

## 2. An endpoint witness for a large product

Suppose $S\ge8$ and $p=p_r\ge97/100$. The construction uses one coordinate for each cut $1\le j\le r$. Define

$$
P=S/4-1,\qquad Z_j=1+S-s_j+P=5S/4-s_j,\qquad b_j=1/Z_j,\qquad w'_j=p_j\sqrt{Z_j}.
$$

First give unscaled scalar data in each coordinate. In coordinate $j$ start at $(-1)^j/p_j$. Before the cut set $g_i=x_i$, $u_i=y_i=0$, so that $g_i=(-1)^{j-i}p_i/p_j$ for $i<j$ and $x_j=1$. From $i=j$ through $N$ set

$$
g_i=b_j,\qquad y_i=1-(1+s_i-s_j)b_j,\qquad u_i=b_j y_i .
$$

These definitions satisfy the steps. All suffix lifted points are nonnegative since $y_N=P b_j$. Now form the vector data by multiplying coordinate $j$'s vectors by $\sqrt{w'_j}$ and summing the lifted values with weights $w'_j$. Use $f_i=u_i+\Vert g_i\Vert ^2/2$ for the resulting data.

**Interpolation.** The minimizer inequalities hold coordinatewise. All finite slacks vanish except those with $i<j\le l$ in the orientation $l\to i$. At such a cut the scalar slack is $(b_j-g_i)y_l$. For any fixed $l>i$ with $i<r$ its weighted sum is

$$
(S-s_l+P)\sum_{j=i+1}^{\min(l,r)}
\left(p_j b_j^{3/2}-(-1)^{j-i}p_i b_j^{1/2}\right).\tag{4}
$$

The signs of the second terms start positive and alternate. Pair each positive one with the next negative one, leaving a positive term if the number of cuts is odd. To see that each full pair contributes nonnegatively put $q'=\sqrt{b_{j+1}/b_j}>1$. Then

$$
\frac{\sqrt{b_{j+1}}-\sqrt{b_j}}{b_j^{3/2}+b_{j+1}^{3/2}}
=\frac{h_j(q')^2}{(1+q')(1+(q')^3)}\le\frac12.
$$

Indeed $1/b_j-1/b_{j+1}=h_j$ and $(1+q')(1+(q')^3)\ge4(q')^2$ by the arithmetic-geometric mean inequality. Since $p_i\le1$ and $p_j,p_{j+1}\ge p>1/2$, the positive terms $p_j b_j^{3/2}+p_{j+1} b_{j+1}^{3/2}$ cover the possible loss. Thus (4) is nonnegative. This proves every interpolation inequality and supplies a genuine smooth convex instance after scaling the starting norm to one.

**Endpoint gap.** The squared starting norm before scaling is $\sum_{j=1}^r\sqrt{Z_j}/p_j$ and the unscaled final gap is $(P+1/2)\sum_{j=1}^r p_j Z_j^{-3/2}$. Hence

$$
2m_0^2 U\ge p^2 m_0^2(1+2P)
\frac{\sum_{j=1}^r Z_j^{-3/2}}{\sum_{j=1}^r Z_j^{1/2}}.
$$

Every step before $r$ lies in $[1+p,2]$. With $Z(x)=5S/4-x$, monotonicity on each subinterval gives

$$
\frac{\sum Z_j^{-3/2}}{\sum Z_j^{1/2}}
\ge\frac{1+p}{2}
\frac{\int_0^{s_r} Z(x)^{-3/2} dx}{\int_0^{s_r} Z(x)^{1/2} dx}
\ge\frac{1+p}{2}\frac{384}{175S^2}.
$$

The ratio of integrals increases with its upper endpoint because it is a weighted mean of the increasing function $Z(x)^{-2}$. At $15S/16$ the final $Z$ is one quarter of the initial $Z$, giving the stated value by integration.

We have $m_0^2\ge S+\sqrt S$ and $1+2P=S/2-1$. For $S\ge8$ we have $(S+\sqrt S)(S/2-1)\ge S^2/2$, since $S\ge2\sqrt S+2$. Thus

$$
2m_0^2 U\ge p^2\frac{1+p}{2}\frac{192}{175}
\ge\frac{5560719}{5468750}>1.
$$

This proves the first alternative with the first average from Section 1.

## 3. Recovering extra averaging weight from a small product

Assume $S\ge128$ and $p_r<97/100$. We need an estimate that translates squared gradient norms into usable positive weights in (1).

For $0\le i<N$ put $\tau_i=S-s_i$ and $H_i=\sum_{i\le j<N} h_j u_j$. For any $0<\lambda<1$,

$$
G_i\ge(1+\lambda/2)H_i-\tau_i u_i-
\frac{\lambda^2}{4(1-\lambda)}\Vert x_N\Vert ^2.\tag{5}
$$

Indeed compare squared distances to the fixed point $y_i$ from visit $i$ through the endpoint. Interpolation gives $g_j\cdot(y_j-y_i)\ge u_j-u_i$, so the analogue of (3) yields

$$
G_i\ge\Vert x_N-y_i\Vert ^2+2H_i-2\tau_i u_i.
$$

Since $\Vert x_i-x_N\Vert ^2\le2G_i+2\Vert x_N-y_i\Vert ^2$, we get $G_i\ge\Vert x_i-x_N\Vert ^2/4+H_i-\tau_i u_i$. Complete a square to bound

$$
\Vert x_i-x_N\Vert ^2\ge\lambda\Vert x_i\Vert ^2-\frac{\lambda}{1-\lambda}\Vert x_N\Vert ^2.
$$

Using (3) to give $\Vert x_i\Vert ^2\ge\Vert x_N\Vert ^2+2H_i$ proves (5).

Now $\sum_{i<r}\rho_i\ge1-p_r^2>1/20$. The gradient norms are nonincreasing because adding the two consecutive interpolation inequalities gives

$$
h_i(G_i-G_{i+1})\ge(2-h_i)\Vert g_i-g_{i+1}\Vert ^2.
$$

Consequently (3) has an additional total term of at least $G_r/20$. We use (5) on a short initial part of the remaining tail to spread its negative $u_i$ terms.

In detail, $s_r<15S/16+2$, so $\tau_r>3S/64$ and $r<N$. Let $l$ be the first index with $\tau_l\le3\tau_r/4$, using $\tau_N=0$. Put

$$
\omega_i=h_i/(s_l-s_r)\quad(r\le i<l),\qquad \omega_i=0\quad\text{otherwise}.
$$

Then $\sum\omega_i=1$ and $s_l-s_r\ge\tau_r/4$. The **second average** uses (2) with

$$
c=959/960,\qquad
w_j=h_j+\frac1{40}\left(\frac98 h_j\sum_{i\le j}\omega_i-\tau_j\omega_j\right).\tag{6}
$$

Indeed $G_r/20\ge\sum\omega_i G_i/20$. Substitute (5) with $\lambda=1/4$ into this last expression in (3) summed over all steps. The coefficient of $\Vert x_N\Vert ^2$ decreases by $1/960$, giving exactly (1) and (6). Since $\tau_j\omega_j\le4h_j$, all the weights are positive. Their sum is

$$
A=S+\frac1{320}\sum_i\omega_i\tau_i>S+\frac{9S}{81920}.
$$

Finally $m_1<S/10$ for $S\ge128$ by substitution in its quadratic. Also $1-\sqrt c<1/1800$. Hence

$$
A+\sqrt c m_1-m_1^2 > S\left(\frac9{81920}-\frac1{18000}-\frac1{20000}\right)>0.
$$

It follows that the positive root $M$ used by the second average satisfies $M>m_1$. This proves its strict guarantee and completes the theorem.

## Scope

Only the comparison with the actual endpoint is asserted. The theorem restricts the possible obstruction range for all dimensions taken together. The lower witness need not exist in a prescribed small dimension. The averages and upper bounds themselves apply in every dimension, and all their coefficients depend only on the supplied schedule.

## Reproducing the algebra checks

Use Python 3.10 or later with assertions enabled. Run the command from this directory.

~~~sh
python3 -B check_direct.py
~~~

The script printed `PASS. 2006 ordered interpolation comparisons and 20 distance identities.` It bounds the square-root weights by rational intervals, checks every ordered pair of the resulting data for six schedules, and verifies the endpoint ratios, constants and distance expansions. These are finite cross-checks. The universal statements rely on the mathematical argument above.
