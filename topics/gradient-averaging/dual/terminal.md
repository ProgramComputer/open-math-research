# Terminal strictness for every positive schedule

Use the notation and dual orientation of the [variation argument](variation.md). Let $v_i=I_{\star i}$ and $K=\Vert k\Vert ^2$. Suppose an unrestricted extremizer above the benchmark satisfies all suffix inequalities.

## Derivative conventions

I checked the signs in the dual form and the return-removal argument in [the variation argument](variation.md). The optimal dual matrix annihilates each coordinate trajectory, since the primal Gram matrix is positive semidefinite and its product trace with the dual matrix is zero. In the notation of the draft the finite $y_i$ and $g_i$ derivatives, before substituting $y_i=x_0-\sum_{j<i}h_jg_j-g_i$, are $p_i-\mathbf1_{i=N}k$ and $-q_i-\mathbf1_{i=N}k$ respectively. This gives the displayed recurrence including the endpoint signs. At an optimum every pair of tight consecutive arcs $l\to i\to j$ gives $(g_j-g_i)\cdot(y_i-y_l)=I_{lj}\ge0$. Hence $p_i\cdot q_i\ge0$ and $p_N=q_N=0$. The derivative identities for scalar kernel vectors in the connectivity and diagonal tests need no tightness hypothesis. The proof of terminal shortcutting is also sound. In the new form the only dependence on $k$ is $\Vert k\Vert ^2/2-k\cdot(x_N-\bar y)$. At its minimizer $q_N$ for the old form vanishes, so both quadratic forms have equal value there.

The connected-support argument and the $u_i=0$ tail contradiction check out. In particular they imply $u_i>0$ at every finite site, even for short steps. This kills all return arcs for every optimal dual. Connectivity also holds for the dual obtained by removing all terminal outflow. The affine-hull test applies to every maximizing trajectory after the first trajectory excludes return arcs. In the proof of the separate intermediate-source result, the one-step estimate can alternatively be taken from [the prefix note](../prefix-affine.md), with $r=0$.

## Strict minimum of the lifted values

In fact

$$
u_i>u_N>0\qquad(0\le i<N),\qquad \lambda_{\star N}>0.
$$

The last inequality holds for every optimal dual. In particular $v_N=0$ at every optimal trajectory for this schedule. No lower bound on the steps is needed.

For $h_i\ge1$ the argument in the draft gives $u_i\ge u_N+K$ by expressing $y_i$ as a convex combination of $x_i,x_{i+1}$. For $h_i<1$ put $e=y_i-y_{i+1}$. Then $g_{i+1}=(1-h_i)g_i+e$. Adding the interpolation inequalities gives $(h_i g_i-e)\cdot e\ge0$, whence

$$
u_i-u_{i+1}\ge g_{i+1}\cdot e\ge\Vert e\Vert ^2/h_i.
$$

By backward induction $u_i\ge u_N$. Equality at an earlier index forces a whole tail of steps shorter than one, with $y_i=y_N$ and $g_i=c_i k$ for $c_i>1$ throughout the nonterminal part of that tail. In particular $v_i=v_N+(c_i-1)k\cdot y_N>0$ there because $k\cdot y_N\ge u_N>0$.

Use an optimal dual with no outflow from $N$. Suppose this nonterminal tail is nonempty. For each $i$ there, no incoming arc from the minimizer is tight, and

$$
q_i\cdot g_i=\sum_j\lambda_{ji}(u_i-u_j)\le0.
$$

Because $w_N=k$, backward induction gives $q_i=0$ and $w_i=(1-h_i)w_{i+1}$ a positive multiple of $k$. Indeed $w_{i+1}$ is a positive multiple of $g_i$, and $h_i q_i\cdot w_{i+1}\ge\Vert q_i\Vert ^2$. The sum in the last display therefore vanishes, forbidding every incoming arc from a site of larger lifted value. By the no-outflow choice the nonterminal tail receives no arc from $N$ either. Balance forces it to be disconnected, a contradiction.

Finally $q_N\cdot k=0$ implies $\sum_j\lambda_{jN}(u_j-u_N)=0$. All finite incoming sites have strictly larger $u_j$, and total inflow is at least one. So $\lambda_{\star N}>0$ for any optimal dual, as asserted.

## An intermediate source when only the first step is at least one

Assume $N\ge2$, $h_0=a\ge1$, with the later steps arbitrary and positive. In every reduced optimal dual some $\psi_i=\lambda_{\star i}>0$ for $0<i<N$. As before $\psi_0>0$ by the isolated-coordinate diagonal test, using $\psi_N>0$ above when $a=1$.

Suppose to the contrary that only $\psi_0,\psi_N$ are positive. The proof in [the variation argument](variation.md) already works if $1\le a\le3/2$, as the contradiction $k\cdot(x_2-x_N)=-h_1K<0$ needs only $h_1>0$.

If $a>3/2$, the estimate for step $3/2$ at the point of that segment gives $U\le1/8$. The two scalar diagonal tests give

$$
\frac{\psi_0^2}{4U}\le\psi_0-(a-1)\sum_{0<i<N}\lambda_{i0},\qquad
\frac{\psi_N^2}{4U}\le\frac12.
$$

Since $\psi_0+\psi_N=1$ we must have $U=1/8$ and $\psi_0=\psi_N=1/2$, with equality in both tests. In particular $\lambda_{i0}=0$ throughout. Use the first test's kernel vector $x_0=2$, $g_0=1$, all other gradients zero. It has $y_0=1$ and $y_i=2-a$ for $i>0$. All $p_i$ for $i>0$ vanish, so $w_i=0$ there. Consequently $q_i=0$ for $0<i<N$. Yet $q_i=(1-a)\lambda_{0i}$, forcing all such $\lambda_{0i}=0$. No arc enters the intermediate block from either endpoint or the minimizer. Balance disconnects this block, a contradiction.
