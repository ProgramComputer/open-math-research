# A separation test for averaged gradient descent

ProgramComputer with OpenAI Codex, 25 December 2026. Research notes for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). No novelty claim.

The aim is to decide whether a fixed convex combination can strictly improve on the *actual* worst endpoint objective for the same positive steps. The benchmark by itself cannot answer that question by an upper bound on the average. The one-dimensional Huber function forces every other average to exceed the benchmark. The precise question is whether the average can still do better than the endpoint when the endpoint also exceeds the benchmark.

Normalize the minimizer, minimum and derivative there to zero, the initial radius and the gradient Lipschitz constant to one. This follows by writing $\hat f(x)=(f(x_{\star}+D x)-f(x_{\star}))/(LD^2)$. For $N$ steps let $g_i=\nabla f(x_i)$, $k=g_N$, $f_i=f(x_i)$ and $x_{i+1}=x_i-h_i g_i$. Write $U$ for the unrestricted worst $f_N$, $B=1/(2+4\sum_i h_i)$, and

$$
a_i=\langle k,x_i-x_N\rangle=\sum_{j=i}^{N-1}h_j\langle k,g_j\rangle,\qquad 0\le i<N.
$$

Let $V$ be the largest $f_N$ subject also to $a_i\ge0$ for every earlier iterate. A subscript 1 on either optimum will restrict the ambient dimension to one.

## Lemma 1. Fixed averages and one adversarial trajectory

For any fixed positive schedule in unrestricted finite dimension, an average strictly improves the worst gap if and only if $V<U$. Consequently, the open problem is exactly whether $V=U>B$ can occur.

**Proof.** Record the Gram matrix of $x_0,g_0,\ldots,g_N$ and the $N+1$ values. Include the zero minimizer as an additional site with gradient and value zero. Admissibility is equivalent to positive semidefiniteness, $\Vert x_0\Vert ^2\le1$, and the following linear inequalities in these data, including all ordered pairs involving the minimizer.

$$
f_i-f_j\ge \langle g_j,x_i-x_j\rangle+\tfrac12\Vert g_i-g_j\Vert ^2 .
$$

Here is the smooth convex interpolation argument, following [Taylor, Hendrickx and Glineur, Theorem 4](https://arxiv.org/pdf/1502.05666v6#page=10). For necessity apply the unit descent step at $x_i$ to $f-\langle g_j,\cdot\rangle$, which has a minimum at $x_j$. Conversely realize the Gram matrix in $\mathbb R^{N+2}$. Put $y_i=x_i-g_i$ and $u_i=f_i-\Vert g_i\Vert ^2/2$. The inequalities say that the maximum $\phi$ of the affine functions $u_j+\langle g_j,y-y_j\rangle$ has value $u_i$ and subgradient $g_i$ at each $y_i$. Therefore

$$
f(x)=\min_y\left(\phi(y)+\tfrac12\Vert x-y\Vert ^2\right)
$$

has the prescribed data. Indeed the minimizer $Y(x)$ is unique by coercivity and strict convexity, and $x-Y(x)$ is a subgradient at $Y(x)$. Monotonicity of subgradients implies $\Vert (x-Y(x))-(z-Y(z))\Vert ^2\le\langle x-z,(x-Y(x))-(z-Y(z))\rangle$. The supporting affine function at $Y(x)$ gives a lower tangent bound for $f$ with slope $x-Y(x)$, and using $Y(x)$ as a trial point at $z$ adds at most $\Vert x-z\Vert ^2/2$ to the tangent. Thus $f$ is convex and differentiable with 1-Lipschitz gradient. In particular $Y(x_i)=y_i$ and the zero site is a minimizer.

This feasible set is compact. Indeed $\Vert g_i\Vert \le\Vert x_i\Vert$, $\Vert x_{i+1}\Vert \le(1+h_i)\Vert x_i\Vert$ and $0\le f_i\le\Vert x_i\Vert ^2/2$ bound all entries. Closedness follows from the inequalities. The linear image of the maximizing face $f_N=U$ under $a$ is compact and convex.

If $V=U$, a maximizing instance has nonnegative directional derivative at the endpoint toward every other iterate. Convexity gives a gap at least $U$ for every average on that very instance.

If $V<U$, the image misses the closed nonnegative orthant. Strict separation from this cone gives nonnegative $w_i$ of sum one and a number $\delta>0$ such that $\sum w_i a_i\le-2\delta$ on the whole face. By compactness, for some $\eta>0$ this sum is at most $-\delta$ whenever $f_N\ge U-\eta$. Let $z=\sum w_i x_i$, and choose $M>0$ bounding both $\Vert z-x_N\Vert$ and $\Vert k\Vert$. For $0<e<1$,

$$
f((1-e)x_N+e z)\le f_N+e\sum w_i a_i+ e^2 M^2/2 .
$$

Taking $e$ so small that $e M^2\le\delta$ and $3eM^2\le\eta$ yields a uniform reduction by at least $\min(e\delta/2,\eta/2)$. This proves both directions. The unrestricted dimension is essential for the convexity step. In fixed dimension the same separation argument only tests whether the convex hull of the maximizing image meets the orthant. It does not guarantee that a single trajectory realizes the intersection.

## An equivalent test which only uses the history

Let the history contain all sites before $N$ and the zero minimizer. For a probability vector $b$ on this list write $\bar y=\sum b_i y_i$ and $\bar u=\sum b_i u_i$. The point $x_N$ is already determined by the history. The largest possible value at an arbitrary output $z$ is

$$
F(z)=\min_b\left(\bar u+\tfrac12\Vert z-\bar y\Vert ^2\right).
$$

The simplex formula is [Drori’s interpolant, Definition 2.1 and Theorem 1](https://arxiv.org/pdf/1606.01424v1#page=5) with unit smoothness and auxiliary set $\lbrace 0\rbrace$. See the [published version](https://doi.org/10.1016/j.jco.2016.11.001). For the upper bound fix $b$ and put $z_i=z+y_i-\bar y$. Their barycenter is $z$. Smoothness at $x_i$ gives

$$
f(z_i)\le u_i+\tfrac12\Vert z_i-y_i\Vert ^2=u_i+\tfrac12\Vert z-\bar y\Vert ^2.
$$

Take the weighted sum and apply convexity at $z$. This holds for every $b$. For attainment use the function $\Phi(y)$ equal to the minimum $\bar u$ among representations $\bar y=y$ and $+\infty$ outside the convex hull. Its epigraph is the convex hull of finitely many points plus the vertical ray. Thus $\Phi$ is closed and convex and has $g_i$ as a subgradient at $y_i$ by the interpolation inequalities. Its envelope is $F$ and interpolates the history. In particular the gradient there at $x_N$ is $x_N-\bar y$ for any minimizing $b$.

For an endpoint-maximizing trajectory the last gradient agrees with this envelope's gradient. Both functions agree there and the envelope dominates the original function everywhere, so the derivative of their difference vanishes. A potential obstruction therefore requires $x_N$ to be the nearest point in the convex hull of the visited iterates to this $\bar y$. The representation is useful because it separates the last oracle call from the earlier data.
