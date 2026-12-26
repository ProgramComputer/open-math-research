# Endpoint variation for issue 693

These notes concern the [objective-gap converse](../README.md). The [separation criterion](../summary.md) reduces failure to a single worst trajectory on which the endpoint minimizes the objective over the convex hull of the visits. No priority or formal verification claim. The full converse remains open in this note. All dimensions are available, with $L=D=1$ and a zero minimizer, gradient and value. For $N\ge1$, write $g_i=\nabla f(x_i)$, $x_{i+1}=x_i-h_i g_i$ with $h_i>0$ and $U$ for the worst endpoint objective, $S=\sum h_i$, $k=g_N$. The Huber example gives $U\ge 1/[2(1+2S)]>0$, so an optimal trajectory has $\Vert x_0\Vert =1$ by scaling.

## What the reductions show

Suppose $U>1/[2(1+2S)]$ and a maximizing trajectory satisfies $k\cdot(x_i-x_N)\ge0$ at all earlier sites. I call this an obstruction. The arguments below show the following necessary conditions.

* The descent residual $f_i-\Vert g_i\Vert ^2/2$ is strictly positive for **every** finite site on this trajectory. No optimal dual sends flow back to the minimizer.
* The gradients span at least two dimensions and their affine hull contains zero. The affine hull conclusion holds at every optimizer for the same schedule.
* Some positive-multiplier arc strictly increases the gradient projection onto $k$. This follows by working backwards from the endpoint in the dual recurrence.
* If every step is at least one, there is an optimal dual with positive weights on $\star\to0$ and $\star\to N$ and with no arc leaving $N$. In particular both endpoint contacts with the minimizer hold **at every optimizer**.

The [terminal argument](terminal.md) extends the contact at $N$ to all positive steps, and the initial contact to all schedules with $h_0\ge1$. The [independent review](review.md) includes a separate derivation.

The unsettled step is to rule out a multidimensional maximizer satisfying these conditions and all suffix inequalities, or to certify one with its own dual. Positivity of $f_i-\Vert g_i\Vert ^2/2$ alone is not expected to suffice.

## Adjoint identities

Put $y_i=x_i-g_i$ and $u_i=f_i-\Vert g_i\Vert ^2/2$. The interpolation residual is

$$
I_{ij}=u_i-u_j-\langle g_j,y_i-y_j\rangle.
$$

Take the auxiliary site $\star$ to have all data zero. The [interpolation conditions](../history.md) say that $I_{ij}\ge0$ on ordered pairs of distinct sites. There are nonnegative multipliers $\lambda_{ij}$ supported on zero residuals whose net outflow is one at $\star$ and minus one at $N$. To see dual attainment, choose an interior feasible data set using a diagonal quadratic with $N+2$ distinct eigenvalues in $(0,\min(1,1/\max h))$ and start with all coordinates nonzero and norm strictly below one. The coordinate polynomials for $x_0,g_0,\ldots,g_N$ have distinct degrees $0,1,\dots,N+1$ and nonzero leading coefficients. This gives a positive definite Gram matrix. Distinct sites have strict interpolation because the Hessian and its complement are positive definite. Slater duality applies. The homogeneous quadratic form

$$
U\Vert x_0\Vert ^2-\frac12\Vert k\Vert ^2+\sum_{i,j}\lambda_{ij}\langle g_j,y_i-y_j\rangle
$$

is positive semidefinite and vanishes at each optimum. Here $y_i=x_0-\sum_{j<i}h_j g_j-g_i$ for finite sites.

Define

$$
p_i=\sum_j\lambda_{ij}(g_j-g_i),\qquad q_i=\sum_j\lambda_{ji}(y_i-y_j).
$$

For $\lambda_{ij}\lambda_{li}>0$, tightness gives $\langle g_j-g_i,y_i-y_l\rangle=I_{lj}\ge0$. Thus $p_i\cdot q_i\ge0$, and indeed $q_i\cdot(g_j-g_i)\ge0$ for each tight outgoing arc. Differentiating the vanishing quadratic in $g_N$ gives $p_N+q_N=0$, hence both vectors vanish. The vanishing of both vectors uses tightness of the interpolation constraints on the support. On arbitrary scalar vectors in the kernel of the dual form, only the sum need vanish. See the [one-step example](review.md). Setting $w_N=k$, the remaining derivatives in $g_i$ and $x_0$ give

$$
w_i=w_{i+1}-p_i,\qquad h_i w_{i+1}=p_i+q_i,\qquad
w_0=2U x_0=\sum_j\lambda_{\star j}g_j.
$$

In particular $p_i\cdot w_{i+1}\ge\Vert p_i\Vert ^2/h_i$. Summing the equations and using flow gives another identity

$$
x_N=w_0+\sum_{i<N}h_i w_{i+1}-\sum_i\lambda_{i\star}y_i.
$$

## A sufficient condition for the benchmark

If $\langle k,g_j-g_i\rangle\le0$ on every positive outgoing arc of every finite site, then the identities force $U=1/[2(1+2S)]$. In fact start with $w_N=k$. Induct backwards using $p_i\cdot k\le0$ and $p_i\cdot w_{i+1}\ge\Vert p_i\Vert ^2/h_i$. This gives $p_i=0$ and $w_i=k$ throughout. Since $q_i=h_i k\ne0$ for all $i<N$, no such site can be isolated.

Every site before $N$ has a directed positive-multiplier path to $N$ or $\star$. Otherwise the set of sites with neither path has no outgoing arcs to its complement and, by balanced flow, no incoming arcs from its complement either. Summing $q_i$ there gives zero by balanced flow, contradicting $q_i=h_i k$. The harmonic equations $p_i=0$ now imply $g_i=c_i k$, $0\le c_i\le1$, by the finite maximum principle applied to all scalar projections with boundary data at $\star$ and $N$. No $g_i$ can vanish, since the later iterates would be stationary. Projecting $p_i=0$ onto $k$ forces equality along every outgoing arc from $i<N$ by the sign assumption, so all $g_i=k$. Finally $U\le k\cdot x_N-\Vert k\Vert ^2/2=k\cdot x_0-(S+1/2)\Vert k\Vert ^2\le1/[2(1+2S)]$.

For $U$ strictly above the benchmark, choose the last index $r$ with $p_r\ne0$. It exists by the same proof if the sign assumption is omitted and replaced by $p_i=0$ throughout. For this version of the argument use $q_i\cdot(g_j-g_i)\ge0$ and $q_i=h_i k$ to obtain equality along every outgoing arc. Then $w_{r+1}=k$ and

$$
\sum_j\lambda_{rj}\langle k,g_j-g_r\rangle\ge\Vert p_r\Vert ^2/h_r>0.
$$

Thus some tight arc increases the projected gradient. On a hypothetical obstruction the suffix inequalities give $k\cdot x_i\ge k\cdot x_N>0$ for every $i$. They do not immediately order the projected gradients on the tight arcs.

## An affine-hull obstruction

Suppose the maximizing trajectory satisfies all suffix inequalities $a_i=k\cdot(x_i-x_N)\ge0$. Set $G_i=k\cdot g_i$, $s_i=\sum_{j<i}h_j$. Then

$$
u_i\ge U+\Vert k\Vert ^2/2+a_i-G_i.
$$

If $u_i=0$ for $i<N$, then $G_i>0$ and $a_i=h_i G_i+a_{i+1}\ge h_iG_i$, so $h_i<1$. Moreover $y_i$ is a minimizer by the descent lemma. The gradient at the next point $y_i+(1-h_i)g_i$ must be $(1-h_i)g_i$. Indeed the gradient is zero at $y_i$ and $g_i$ at $x_i$, and Lipschitz continuity attains equality between those endpoints. The value follows by integration along this segment. Thus $u_{i+1}=0$ and the assertion propagates to the endpoint. In particular the affine hull of the sampled gradients contains zero in this case.

Assume instead that the affine hull avoids zero. There is then a linear functional $\ell$ taking value one on each $g_i$. No return arc $i\to \star$ with $i<N$ is active, by the preceding paragraph. Also $\ell(p_N)=-\lambda_{N\star}=0$. Consequently all return multipliers vanish, and the total multiplier leaving $\star$ is one. By the adjoint initial identity $X=\ell(x_0)=1/(2U)$. The positive semidefinite dual quadratic vanishes on the scalar projection $X,1,\ldots,1$, since it vanishes on each coordinate trajectory and its nullspace is linear. Since all arcs now target finite sites, flow telescopes on the scalar projection. Its scalar value is

$$
0=U X^2-1/2-\ell(y_N)=U X^2-X+S+1/2.
$$

This gives $U=1/[2(1+2S)]$. Hence a putative obstruction above the benchmark must have zero in the affine hull of its gradients. Its gradients cannot be collinear either. Otherwise $x_0$ and all subsequent points lie on their line by the adjoint initial identity, and the suffix inequalities put every point on the same side of $x_N$ along $k$. Monotonicity gives $G_i\ge\Vert k\Vert ^2$ throughout, which yields the benchmark by completing the square as before. Thus the gradient rank must be at least two and there must be strictly more distinct gradients than their rank. This test applies to the whole maximizing face in the sense that it suffices for its relative-interior Gram matrix to have a scalar projection with constant nonzero gradients and no return multipliers. It does not rule out lower-rank trajectories merely by looking at one arbitrary optimizer.

In fact one may use two different optima. If one optimum obeys all suffix inequalities and another has a functional $\ell$ constant one on its gradients, then again $U$ equals the benchmark. Any $\lambda_{i\star}>0$ for $i<N$ forces $u_i=0$ at both optima. The first forces $h_i<1$, and the second must have $g_{i+1}=(1-h_i)g_i$, a contradiction. The rest of the projection argument uses the second optimum only.

## A strictly positive residual at every site

First the positive-multiplier graph is connected if orientations are ignored. Indeed $\star$ and $N$ must belong to the same component by flow. For any other component $C$, set scalar $x_0=0$ and $g_i=1$ on $C$ and zero elsewhere. The dual quadratic vanishes because all contributions from $C$ sum to zero by balanced internal flow. Thus this test vector is in the kernel. In these scalar data $p_i=0$ everywhere, $k=0$, and the derivative equations give $q_i=0$ for all finite $i$. But

$$
\sum_{i=0}^N q_i=y_N+\sum_{i=0}^N\lambda_{i\star} y_i<0
$$

since $y_N=-\sum_{i\in C}h_i<0$ and every $y_i\le0$. This contradiction proves connectivity.

Now suppose a maximizing trajectory satisfies all suffix inequalities and that $u_r=0$ at some first index $r\le N$. The argument above gives $u_i=0$ and $g_i$ a positive multiple of $k$ throughout $r\le i\le N$, with $h_i<1$ on the steps in that tail. For each such $i$,

$$
q_i\cdot g_i=\sum_j\lambda_{ji}(u_i-u_j)=-\sum_j\lambda_{ji}u_j\le0.
$$

Already $q_N=0$. Starting at $w_N=k$, induct backwards on the tail. Since $w_{i+1}$ is a positive multiple of $g_i$, we have $q_i\cdot w_{i+1}\le0$. But $h_i q_i\cdot w_{i+1}\ge\Vert q_i\Vert ^2$, forcing $q_i=0$ and $w_i=(1-h_i)w_{i+1}$ a positive multiple of $k$. Thus no positive-multiplier arc enters the tail from a prefix vertex. No prefix vertex sends flow to $\star$ either, because its $u_j$ is strictly positive. Balanced flow then disconnects the prefix entirely. Connectivity forces $r=0$ and the collinearity argument gives the benchmark.

Consequently a hypothetical obstruction above the benchmark has $u_i>0$ at **all** finite sites. For every dual optimum all $\lambda_{i\star}$ vanish. Flow leaving $\star$ sums to one and the identities simplify to

$$
2U x_0=\sum_j\lambda_{\star j}g_j,\qquad x_N=2U x_0+\sum_i h_i w_{i+1}.
$$

If another optimum has $u_j=0$, that alone does not force $\lambda_{j\star}>0$, so the argument above only rules out that trajectory satisfying every suffix inequality.

## Further consequences in a possible exceptional case

If $h_i\ge1$ for all steps then the projected values $X_i=k\cdot x_i$, $Y_i=k\cdot y_i$ obey

$$
Y_i=(1-1/h_i)X_i+X_{i+1}/h_i\ge X_N=Y_N+\Vert k\Vert ^2,\qquad i<N.
$$

Consequently $u_i\ge u_N+\Vert k\Vert ^2$ for $i<N$. Since $q_N=0$, $Y_N$ is a weighted average of incoming projected $Y_i$. Therefore an arc $\star\to N$ must have positive weight. Writing $t_N=\sum_i\lambda_{iN}\ge1$ gives $\lambda_{\star N}\ge t_N\Vert k\Vert ^2/X_N$. In particular $v_N=I_{\star N}=0$. It follows that $X_N=U+\Vert k\Vert ^2/2$. When some steps are shorter, the same conclusion $\lambda_{\star N}>0$ holds if one separately knows $Y_i>Y_N$ at all earlier sites.

A useful identity that also holds for shorter steps is

$$
u_N k=\sum_i u_i p_i+\sum_i(q_i\cdot g_i)g_i.
$$

Indeed $q_i\cdot g_i=\sum_j\lambda_{ji}(u_i-u_j)$ by tightness, and the remaining terms cancel by flow. It does not require any step cap.

## Forced initial contact when all steps are at least one

The initial contact $I_{\star 0}=0$ is necessary in every hypothetical obstructing instance in this range. More precisely the contact holds at every maximizing trajectory for that schedule, so it holds separately in each scalar constituent of a maximizing orthogonal mixture.

Put $\psi_j=\lambda_{\star j}$. For the scalar dual test with $x_0=0$, $g_0=1$ and every other gradient zero, the quadratic form gives

$$
\psi_0-(h_0-1)\sum_{i>0, i\ne\star}\lambda_{i0}\ge0.
$$

If $\psi_0>0$ the assertion follows by complementarity. Otherwise $h_0>1$ is impossible, as vertex zero would have no incoming arcs and by flow no outgoing arcs, contradicting connectivity. If $h_0=1$, the scalar test is in the kernel, with $y_i=-1$ at every finite site. Its derivative equation $p_N+q_N=0$ gives $\lambda_{N0}=\psi_N>0$. Thus $I_{N0}=0$ on every primal optimum. At the actual optimum $q_N=0$, so

$$
\sum_i\lambda_{iN}I_{i0}=(g_0-k)\cdot q_N=0.
$$

All terms are nonnegative and $\psi_N>0$, forcing $I_{\star 0}=0$ as claimed.

The same diagonal test at any $r<N$ gives

$$
\psi_r+\sum_{i<r}\lambda_{ir}-(h_r-1)\sum_{N\ge i>r}\lambda_{ir}\ge0.
$$

If $h_r\ge1$ and $r$ receives no incoming arc from an earlier site or $\star$, the only possibility is $h_r=1$. The test has $y_i=0$ for $i<r$ and $y_i=-1$ later including $r$. Its derivative gives $\lambda_{Nr}=\psi_N+\sum_{i<r}\lambda_{iN}>0$ and the preceding proof forces $I_{\star r}=0$. Thus every noncontact site has a positive incoming arc from a strictly earlier site.

## Removing terminal outflow

One can always take a dual optimum with no arc leaving $N$. Let $t=\sum_i\lambda_{iN}\ge1$ and $\alpha_i=\lambda_{iN}/t$. Replace the incoming arc weights by $\alpha_i$, remove every outgoing weight $\lambda_{Nj}$, and add $\alpha_i\lambda_{Nj}$ to $\lambda_{ij}$ for all $i,j\ne N$, discarding self-arcs. This preserves the balances, nonnegativity and objective bound. With $\bar y=\sum_i\alpha_i y_i$, the change in the dual quadratic is

$$
\sum_j\lambda_{Nj}\langle g_j-k,\bar y-y_N\rangle=-\langle p_N,q_N\rangle/t.
$$

To prove positive semidefiniteness, fix arbitrary earlier data. The new quadratic depends on $k$ through $\Vert k\Vert ^2/2-\langle k,x_N-\bar y\rangle$. Its minimum occurs at $k=x_N-\bar y$, where $q_N=0$ for the old weights. There its value equals the old nonnegative quadratic. This proves feasibility of the new dual.

Under the obstruction hypotheses with every $h_i\ge1$, such a dual has $\psi_N>0$. The diagonal test now forces $\psi_0>0$ without the fallback to the indirect contact, since an arc $N\to0$ is impossible. Every finite site $r<N$ receives some positive arc either from $\star$ or from a strictly earlier site. This conclusion concerns a choice of dual and holds simultaneously for all maximizing primal trajectories.

## A source at a strictly intermediate site

Assume $N\ge2$, every $h_i\ge1$, and an obstruction above the benchmark. Use the optimal dual with no terminal outflow, and put $\beta=\sum_{i=1}^{N-1}\psi_i$. I claim $\beta>0$.

First suppose $a=h_0\le3/2$. By the one-step bound in [the prefix argument](../prefix-affine.md) with empty prefix, $U\le f_1\le 1/(2+4a)$. Equality would imply $f_1=f_N$ and hence $k\cdot(x_1-x_N)=0$ and $g_1=k$ by interpolation. But then $k\cdot(x_2-x_N)=-h_1\Vert k\Vert ^2<0$, impossible even when $2=N$. The upper bound on $U$ is therefore strict.

Now test the dual at scalar $x_0=(1-\beta)/(2U)$, $g_0=k=1$ and all intermediate gradients zero. Here $y_0=x_0-1$, $y_i=x_0-a$ at intermediate sites and $y_N=x_0-a-1$. Since all targets of nonzero gradient are $0,N$, collecting their incoming terms gives

$$
0\le a+1/2-\beta-\frac{(1-\beta)^2}{4U}
-(a-1)\left(\sum_{i=1}^{N-1}\lambda_{i0}+\sum_{i=1}^{N-1}\lambda_{iN}\right).
$$

For $\beta=0$ this contradicts the strict bound above.

Next suppose $a\ge3/2$. The point $x_0-3g_0/2$ lies in the first segment. The suffix inequalities and convexity show that its objective is at least $U$, so $U\le1/8$ by the one-step bound. Testing the dual with only $g_0=1$ nonzero and minimizing over $x_0$ gives $\psi_0^2/(4U)\le\psi_0-(a-1)\sum_{i=1}^{N-1}\lambda_{i0}$. Testing with only $k=1$ nonzero gives $\psi_N^2/(4U)\le1/2$. Thus $\psi_0\le4U\le1/2$ and $\psi_N\le\sqrt{2U}\le1/2$. If $\beta=0$, both equal $1/2$, and the second test with $x_0=2$ lies in the dual kernel. At that test, $y_i=2$ for $i<N$, $y_N=1$, $p_N=q_N=0$, and $q_{N-1}=2\psi_{N-1}=0$. The derivative in $g_{N-1}$ forces $h_{N-1}=p_{N-1}=\lambda_{N-1,N}\le1-\psi_N=1/2$, contradicting the step hypothesis.

Thus besides the two endpoint contacts, there must be at least one common intermediate contact with the minimizer. The index of that intermediate contact can depend on the schedule.
