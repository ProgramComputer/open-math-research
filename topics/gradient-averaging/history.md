# Optimizing all output weights in one semidefinite program

Partial result for the objective gap, [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). This note gives a way to compute the best average or the best affine output of a specified gradient descent run. It does not decide the converse for every schedule. No priority or formal verification claim.

Consider [the normalized model](summary.md), with $N\ge1$ and positive steps. In the rest of this note use $i<N$ for a finite history site. Include a minimizer site $\star$. Thus the history records $x_0,g_0,\ldots,g_{N-1}$ and $u_i=f_i-\Vert g_i\Vert ^2/2$, with $y_i=x_i-g_i$ and zero data at $\star$. The point $x_N$ is determined but has no oracle data yet. Let $K$ be the feasible set of history Gram matrices and values. This set is compact and convex by [smooth interpolation](summary.md#lemma-1-fixed-averages-and-one-adversarial-trajectory). The objective below is the **gap itself**, without the factor of two used in the anonymous release.

## 1. Why a common set of weights suffices

Let $S$ be a nonempty closed convex subset of $\sum_{i=0}^N\sigma_i=1$, for example the probability simplex or the whole affine hyperplane. Put $z_\sigma=\sum_{i=0}^N\sigma_i x_i$. Let $b$ be a probability vector indexed by the history sites including $\star$. These auxiliary weights describe the supporting data for the interpolant. Only $\sigma$ determines the output point. Define

$$
Q(H,\sigma,b)=\sum_i b_i u_i+\frac12\left\Vert z_\sigma-\sum_i b_i y_i\right\Vert ^2 .
$$

Given a history $H$, [the envelope formula](summary.md#an-equivalent-test-which-only-uses-the-history) says that the worst possible gap at $z_\sigma$ equals $\min_b Q(H,\sigma,b)$. One and the same interpolating function attains that value at every output point. This is important for comparing a fixed choice with a choice made after seeing the function.

**Proposition 1.** The least possible worst gap for fixed weights in $S$ equals the largest gap an adversary can enforce even if the weights may be chosen after seeing the instance. The latter is $\max_{\mathrm{instances}}\inf_{\sigma\in S} f(z_\sigma)$. An individual instance may have an unattained infimum for unbounded $S$ as explained in [the review](history-review.md#minimax-and-the-sdp). Both values equal

$$
\min_{\sigma\in S,\ b}\ \max_{H\in K} Q(H,\sigma,b).
$$

**Proof.** For each fixed pair of weights the expression is affine in the history Gram matrix and values. For fixed history it is jointly convex in the two sets of weights, being a linear term plus a squared norm of a linear map. It is continuous. [Sion’s minimax corollary following Theorem 3.4, p. 174](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf#page=5) therefore permits us to exchange $\max_{H\in K}$ and $\inf_b$ at each fixed $\sigma$, and also to exchange $\max_{H\in K}$ and $\inf_{\sigma\in S,b}$, since $K$ is compact. In the second exchange, the history envelope attains the adversarial bound everywhere at once. This proves the claimed equality of values. The maximum of the upper semicontinuous infimum over $K$ is attained.

For attainment of the outer minimum, choose a fixed strictly feasible history with positive definite Gram matrix. For instance take a diagonal quadratic with $N+1$ distinct eigenvalues in $(0,\min(1,1/\max_i h_i))$ and an initial vector with positive entries and norm less than one. In each eigencoordinate the coefficients of $x_0,g_0,\ldots,g_{N-1}$ relative to that initial entry are evaluations of polynomials of respective degrees $0,1,\ldots,N$ with nonzero leading terms. These polynomials give an invertible evaluation matrix. Distinct sites have strict interpolation inequalities, since the Hessian and its complement are positive definite and coordinates decrease strictly at every step. On this history $\sigma\mapsto z_\sigma$ is injective on the affine hyperplane, since the successive differences are the independent vectors $-h_i g_i$. Thus its norm tends to infinity if the weights are unbounded. The simplex for $b$ is compact. This one history bounds every sublevel set of the outer minimization. Closedness gives attainment.

The argument also shows that dimension $N+1$ suffices for these worst gaps. It does not extend to an arbitrary prescribed smaller dimension, where the rank constraint need not be convex.

## 2. A single semidefinite program

Use the standard basis vectors for the coordinates $x_0,g_0,\ldots,g_{N-1}$. Write $E$ for the first basis vector and $G_i$ for that of $g_i$, with $G_\star=0$. Define

$$
X_i=E-\sum_{j<i}h_jG_j,\quad Y_i=X_i-G_i\ (i<N),\quad Y_\star=0,\quad c=\sum_{i=0}^N \sigma_i X_i-\sum_j b_jY_j .
$$

The first formula also defines $X_N$. Let $A_{ij}$ be the symmetric part of $G_j(Y_i-Y_j)^{\mathsf T}$. The interpolation constraints read $u_i-u_j\ge \langle A_{ij},M\rangle$ for the history Gram matrix $M$, using the trace inner product.

**Proposition 2.** For the simplex or all affine weights the value in Proposition 1 is the minimum of $t$ over $\sigma\in S$, probability vectors $b$, $t\ge0$ and nonnegative numbers $\lambda_{ij}$ on distinct history sites, subject to

$$
\sum_i\lambda_{ij}-\sum_i\lambda_{ji}=b_j-\mathbf{1}_{j=\star},
\qquad
\mathcal M\succeq0.
$$

Here $\mathcal M$ is the symmetric block matrix with the following entries.

| Block | First column | Last column |
| --- | --- | --- |
| First row | $t EE^{\mathsf T}+\sum_{i,j}\lambda_{ij} A_{ij}$ | $c$ |
| Last row | $c^{\mathsf T}$ | $2$ |

**Proof.** The flow balances give $\sum_i b_i u_i\le-\sum_{i,j}\lambda_{ij}\langle A_{ij},M\rangle$. By the Schur complement the matrix constraint bounds $Q$ by $t E^{\mathsf T} M E\le t$. Conversely for fixed $\sigma,b$ these conditions are exactly the dual of maximizing $Q$ over $K$. The free $u$ variables impose the balances, with the equation at $\star$ following by summation. The radius constraint gives the multiplier $t$. The strict history in Proposition 1 verifies primal Slater, so the dual attains equality. All entries of this lifted matrix are affine in the unknowns.

## 3. Exact reduction for all affine weights

See [the related-work comparison](averaging-screen.md#the-affine-value-and-hallaks-conditional-game) for the relation to Hallak’s scalar continuation map. A separate scalar performance measure suffices to compute the best affine gap. Let

$$
C=\max_{H\in K}\min_{0\le i<N}u_i .
$$

This value is positive by a sufficiently shallow quadratic, and it is itself the optimum of a semidefinite program with a single extra scalar bounded above by each $u_i$. The minimizer site is excluded in this definition.

**Proposition 3.** For arbitrary positive steps the optimal fixed affine gap is $p^2/2$, where $p$ is the unique solution in $(0,1)$ of

$$
p^2/2=(1-p)C .
$$

**Proof.** The freedom in $\sigma$ means the output may be anywhere in $x_0+E_H$, with $E_H$ the span of the finite history gradients. Decompose $x_0=v+w$ with $v\in E_H$ and $w$ perpendicular to this space. Each $y_i$ for $i<N$ belongs to $x_0+E_H$. For fixed $b$, minimizing the squared distance over the affine space therefore leaves squared distance $b_\star^2\Vert w\Vert ^2$. For fixed $q=b_\star$ the remaining mass can go to a site of smallest $u_i$. Hence the best hindsight gap on the envelope is

$$
\min_{0\le q\le1}\left((1-q)\min_{i<N} u_i + q^2\Vert w\Vert ^2/2\right).
$$

Projecting away $w$ preserves all history interpolation inequalities since inner products with all gradients are preserved. By dilation we have $\min_{i<N}u_i\le C\Vert v\Vert ^2$, also valid for $v=0$ since all iterates in the projected history are then at the minimizer. Taking $q=p$ thus bounds the gap by $p^2/2$.

Conversely in a history attaining $C$ the starting vector lies in the gradient span and has norm one. Otherwise projection and dilation increase $C$. For $0<\rho<1$, scale all its vectors by $\sqrt{\rho}$ and its values by $\rho$, then add the same perpendicular vector of length $\sqrt{1-\rho}$ to every finite iterate. Leave the zero site unchanged. The new history is admissible by the same interpolation check and has unit initial norm. Its best hindsight gap equals the minimum over $q$ of $(1-q)\rho C+q^2(1-\rho)/2$. Set $\rho=p/(C+p)$ so this quadratic is minimized at $p$. Its value is exactly $p^2/2$. Proposition 1 gives the same optimum for fixed weights.
