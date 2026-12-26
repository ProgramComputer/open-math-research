# Why a scalar kernel test does not prove rank reduction

Research note on [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 26 December 2026. Use [second-contact.md](second-contact.md) notation and a reduced dual. Keep the same obstruction hypotheses but allow steps above two where explicitly indicated. [Independent agent-assisted review](review.md) passed. No Lean or Rocq verification.

Minimize the dual quadratic over the start and denote its Hessian on the $N+1$ scalar gradients by $M$. At any obstruction the gradient coordinate vectors belong to $\ker M$. We have $\mathbf1^T M\mathbf1=1+2\sum h_i-P>0$. A gradient rank of $N$ would therefore force $M=m m^T$ and we could orient $m$ so $C=\sum_i m_i>0$. A tempting way to constrain this case is to test a negative prefix sum of $m$ by adding $-C/s$ to each entry on a proper prefix of sum $s<0$ in $m$, starting from the all-ones vector. Take $x_0=P\sum_i\psi_i g_i$. One obtains a nonincreasing sequence of gradients in $\ker M$. If all steps are at least one then its lifts also decrease. Terminal stationarity gives $y_N=\sum_{i<N}\lambda_{iN}y_i$, hence $y_N\ge0$ since $\psi_N>0$. These scalar data admit convex interpolation. In fact $y_i-y_{i+1}=(h_i-1)g_i+g_{i+1}>0$ and the total incoming flow at $N$ from finite sites is at least $\psi_0>0$, so $y_N>0$. The derivative obtained by linear interpolation through the origin and $(x_i,g_i)$, extended constantly on both sides, has all slopes in $[0,1]$. Yet $I_{N0}\ge0$ forces $v_0\ge v_N+(g_0-g_N)y_N>0$ for every interpolant, leaving slack on the initial injection. This last observation is due to the [review](review.md).

The problem is complementary slackness. For any interpolated scalar trial the unshortened quadratic is

$$
Q=\frac{x_0^2}{2P}-f_N-\sum_j\psi_j v_j-\sum_{i,j\ \mathrm{finite}}\lambda_{ij} I_{ij}.
$$

Consequently $Q=0$ does not force $f_N=x_0^2/(2P)$. Positive interpolation residuals on the support can account for the entire gap. As a minimal illustration of the sign, take one step $h=3/2$, $P=4$, $\psi_0=\psi_1=\lambda_{01}=1/2$. The minimized matrix is zero. The trial $x_0=2$, $g_0=1$, $g_1=0$ has $x_1=1/2$ and is realized by the convex function with derivative $\min(1,\max(0,x-1/2))$ and zero value at zero. It has $f_1=0$ and $Q=0$ even though the upper bound is $1/2$. Indeed $u_0=1/2$, $v_0=1/2$, $I_{01}=1/2$, and the two weighted residuals add to $1/2$. For unit radius take $f(2x)/4$ and halve gradients and positions. This example illustrates a failed implication at the benchmark. It makes no claim about the existence of an obstruction above it.

For completeness, two sign identities do hold under the rank-one hypothesis. Write $\alpha=\psi_N$, $\beta_i=\lambda_{iN}$ and $s_i=\sum_{l<i}h_l$. Collecting the terminal row gives

$$
m_N^2=1-P\alpha^2,\qquad
m_N m_i=h_i\left(\alpha+\sum_{l\le i}\beta_l\right)-\beta_i-P\alpha\psi_i\quad (i<N).
$$

At a noncontact $\psi_i=0$, so the latter product is strictly positive for $h_i\ge1$. Also

$$
C m_i=h_i+(1+s_i-P)\psi_i+\sum_{j\ \mathrm{finite}}\lambda_{ji}(s_i-s_j)\qquad(i<N).
$$

This follows by differentiating at the all-ones gradient trial after elimination of the start. Therefore if $m_N<0$, every noncontact $i$ with $h_i\ge1$ requires a positive reverse arc entering it. More precisely the incoming weighted time from later sites exceeds $h_i$ plus the incoming weighted time from earlier sites. If $m_N>0$ and $m_0<0$, each noncontact $i$ with $h_i\ge1$ requires a positive arc into site zero from site $i$ or later, since

$$
m_0 m_i=(h_0-P\psi_0)\psi_i+(h_0-1)\lambda_{0i}-\lambda_{i0}-h_i\sum_{l>i}\lambda_{l0}.
$$

Here the latter conclusion uses $h_0\ge1$. These conditional tests do not settle the rank-one case. The separate two-run proof does not assume a dual rank or rely on scalar interpolation of a kernel vector.


## A conditional all-contact reduction

Assume $h_i\ge1$ for every step, with no upper bound needed here. If a reduced optimal dual has no reverse arcs and $M$ has rank one, then all finite sites are contacts. Thus, under no reverse flow, a noncontact implies gradient rank at most $N-1$.

To prove this, suppose $i$ is a noncontact. Write $h=h_0$, $a=\psi_0$, $\gamma=Pa-h$, $Y=y_0$. The first derivative at the actual trajectory with no reverse inflow gives

$$
\gamma\Vert Y\Vert ^2=h u_0+P(h-1)\sum_{j>0}\lambda_{0j} v_j .
$$

This follows by dotting $aY=h x_0/P+(h-1)\sum_{j>0}\lambda_{0j}(g_j-g_0)$ with $Y$. Since $x_0/P$ is a convex combination of contacts, $\Vert Y\Vert ^2\le(P-1)u_0$. Thus $\gamma\ge h/(P-1)$ and $m_0 C=h-(P-1)a\le0$. But $m_i C>0$ from the row sum formula and $m_0 m_i\ge0$ from the mixed entry. Hence $m_0=0$.

In this equality case $M_{00}=2a-Pa^2=0$ and $a>0$, so $a=2/P$ and $h=2-2/P>1$. Here $P>2$ since $\psi_N>0$. The mixed row gives $(h-1)\lambda_{0j}=(Pa-h)\psi_j$ for all $j>0$, including $N$, or $\lambda_{0j}=a(\psi_j+\lambda_{0j})$.

**Deleting the initial site.** Here is the equality case of proportional routing, including the interpolation check from the [review](review.md#equality-and-deletion). Set $\mu_j=\psi_j+\lambda_{0j}$ for $j>0$. Keep every internal arc of the suffix and use $\mu$ for its injections. Put $P'=P-2h=P(1-a)^2>0$. At trial start $X$ with first gradient $G$, translate the suffix by $-a(X-G)$. Its new start is $Z=(1-a)(X-2G)$. We have

$$
\frac{\Vert X\Vert ^2}{2P}-aG\cdot(X-G)=\frac{\Vert Z\Vert ^2}{2P'} .
$$

The endpoint and internal arcs contribute a further $a\sum_j\mu_j g_j\cdot(X-G)$ from translating the lifts and endpoint. This is exactly the remaining contribution from the deleted arcs because $a\mu_j=\lambda_{0j}$. Thus the two quadratic forms agree. For fixed $G$ every $Z$ is attainable by varying $X$. The new form is positive semidefinite, and minimizing over the start gives the principal submatrix on the retained sites. Since $m_0=0$, this matrix still has rank one.

On the actual data take $y_j'=y_j-aY$ and $u_j'=u_j-a u_0$. Pairwise residuals are unchanged and $v_j'=(1-a)v_j+a I_{0j}\ge0$. Where $\mu_j>0$ both terms vanish since $\psi_j=(1-a)\mu_j$ and $\lambda_{0j}=a\mu_j$. The chosen noncontact persists. The translated form vanishes on these data, so its terminal derivative gives $y_N'=\sum_{0<j<N}\lambda_{jN} y_j'$. Dot with $g_N$ and use tightness on incoming arcs to obtain

$$
\mu_N u_N'=\sum_{0<j<N}\lambda_{jN}(u_j'-u_N')\ge0.
$$

Indeed $u_j'-u_N'=u_j-u_N>0$ and $\mu_N>0$. Thus all inequalities to the minimizer hold as well. Interpolation realizes the suffix. Its start is nonzero since $g_N\ne0$. Normalize to unit radius. Complementarity gives final value $1/(2P')$, and $P'<1+2\sum_{j>0} h_j$. Translation and positive rescaling preserve the terminal comparisons and the strict intercept sign, while the dual still has no reverse arcs. Iteration would bring the chosen noncontact to the initial position, contradicting mandatory initial contact.

This is a theorem for one possible rank of the dual, with an additional hypothesis on its support. It does not show that such a dual exists. The argument uses the actual trajectory for the first derivative, which avoids the invalid implication discussed above.
