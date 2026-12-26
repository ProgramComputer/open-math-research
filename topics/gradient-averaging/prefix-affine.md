# A final-step cutoff for prefixes with a potential bound

Partial result for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. [Independent agent-assisted review](prefix-review.md) passed for the original argument. The scalar extension below comes from that review and was checked separately by the coordinator. No priority or formal verification claim. This treats a class at all horizons. The unrestricted converse remains open.

## Setup and prior results

Use the normalized smooth convex model of [history.md](history.md). The start has norm at most one and the minimizer is zero with value zero. Write $n=N-1$, $r=\sum_{i<n}h_i$, $x=x_n$, $g=g_n$, $t=h_n>0$ and $D=r+1$. Thus $x_N=x-tg$. The hypothesis on the prefix is the following inequality for every instance.

$$
\Vert x_0\Vert ^2\ge \Vert x\Vert ^2+2r f(x)+r(r+1)\Vert g\Vert ^2.\tag{P}
$$

This holds for the primitive schedules of [Zehao Zhang and Rujun Jiang, arXiv 2410.12395v2, Definition 2.7 and (2.5), p. 5](https://arxiv.org/pdf/2410.12395v2#page=5) by dropping their nonpositive interpolation terms. See also the [journal record](https://doi.org/10.1137/25M173898X). Their [Theorems 2.6 and 3.2, (3.2), pp. 4–6](https://arxiv.org/pdf/2410.12395v2#page=6), with empty dominant suffix, already give the Huber guarantee for the specific junction step

$$
\beta=\frac{3+\sqrt{8r+9}}4,\qquad 2\beta^2-3\beta=r.
$$

Condition (P) is exactly the inequality in [Benjamin Grimmer, Kevin Shu and Alex L. Wang, Definition 3, (5), p. 5](https://arxiv.org/pdf/2410.16249v2#page=5), on substituting $\eta=1/(1+r)$ and multiplying by $2/\eta^2$. Their definition of an $s$-composable schedule also requires a product equality. Condition (P) alone does not require that equality. Their [Theorem 1, pp. 6–7](https://arxiv.org/pdf/2410.16249v2#page=7) supplies the same junction step for that subclass with empty final schedule.

Shortening the last step by averaging the last two visits is [Anonymous, 20 December 2026, Proposition 1(ii)](https://doi.org/10.5281/zenodo.25459872). The Huber lower bound and strict loss for averaging when it is attained are [Luner and Grimmer, Lemma 3.1 and Theorem 3.1](https://arxiv.org/pdf/2402.12493v4#page=8). The argument below supplies an entire interval of endpoint bounds directly from (P), a lower bound for every affine output, and a distinction between the optimal output and the endpoint above the cutoff. It does not optimize the step schedule.

## Result

Let $B(s)=1/(2+4s)$. Affine weights are real and sum to one. Convex weights are also nonnegative. Under (P), the optimal fixed convex average has worst gap $B(r+\min(t,\beta))$ in unrestricted dimension. Among convex outputs the endpoint is optimal exactly when $t\le\beta$. In that range the endpoint attains the benchmark and all other fixed convex averages strictly lose. For $t>\beta$, the average $(1-\beta/t)x_n+(\beta/t)x_N$ beats the endpoint strictly. In every case the optimal affine output is $x_n-\beta g_n$, attaining $B(r+\beta)$, with no assertion of uniqueness among affine outputs. These statements apply to every fixed dimension at least one as well. For $t\ge\beta$ the endpoint worst gap is exactly $(t-1)^2/(2D^2)$.

## 1. Endpoint bound for all shorter steps

Write $F=f(x-tg)$ and $v=\nabla f(x-tg)$. The nonnegative smooth convex interpolation slacks needed are

$$
J=f(x)-F-t\langle v,g\rangle-\tfrac12\Vert g-v\Vert ^2, \quad U=\langle g,x\rangle-f(x)-\tfrac12\Vert g\Vert ^2, \quad V=\langle v,x-tg\rangle-F-\tfrac12\Vert v\Vert ^2.
$$

Set $Q=r+2t+1$, $A=r(r+2)$ and $B_0=r(t-1)+Qt$. We choose $\lambda=(A+B_0)/(Q-1)$ to eliminate the remaining term in $\langle g-v,v\rangle$ after completing the square in $x$. In detail,

$$
\begin{aligned}
&\Vert x\Vert ^2+2r f(x)+r(r+1)\Vert g\Vert ^2-(2+4r+4t)F\\
&\quad=2(r+\lambda)J+2\lambda U+2(Q-\lambda)V\\
&\qquad+\Vert x-\lambda g-(Q-\lambda)v\Vert ^2 +(A+2\lambda-\lambda^2)\Vert g-v\Vert ^2.
\end{aligned}
$$

To verify the expansion, the coefficient of $\Vert g\Vert ^2$ after removing the slacks and the square in $x$ is $A+2\lambda-\lambda^2$. Half the mixed coefficient in $g,v$ is $B_0-\lambda-Q\lambda+\lambda^2$. These are negatives because $(Q-1)\lambda=A+B_0$. The three residual coefficients sum to zero when $g=v$.

Since $A+B_0=r^2+r+2rt+2t^2+t$ and $Q(Q-1)-(A+B_0)=2rt+2t^2+t$, we have $0<\lambda<Q$. Moreover

$$
A+2\lambda-\lambda^2=(r+2-\lambda)(r+\lambda),\qquad (r+2-\lambda)(Q-1)=r+3t-2t^2.
$$

This proves the upper bound $F\le B(r+t)$ for every $0<t\le\beta$. Equality is possible for the scalar function with derivative $\min(s,(1+2r+2t)^{-1})$ at argument $s$, normalized to value zero at zero and started at one. It is strictly increasing over all visited points, including their convex hull. Thus every other average strictly loses when the endpoint bound holds. Applying the upper bound at $t=\beta$ gives the claimed achievable affine output for every $t$, since the prefix does not use $t$.

## 2. One planar instance enforces the affine value and the cutoff

The lower bound here needs only positivity of the prefix. Since $D=(\beta-1)(2\beta-1)$, put $p=(\beta-1)/D$, so

$$
2Dp^2=1-p,\qquad p^2/2=B(r+\beta).
$$

Choose $a,b>0$ with $a^2+b^2=1$ and $a^2/(4D)=p b^2$. Let $c=a/(2D)$ and start at $(a,b)$. Use the compact triangle $K=\mathrm{conv}\lbrace 0,(c,0),(-c,2pb)\rbrace$ and

$$
f_K(z)=\max_{w\in K}(\langle z,w\rangle-\Vert w\Vert ^2/2).
$$

As proved directly in [gap-example.md, §2](gap-example.md#2-a-two-dimensional-endpoint-instance), the gradient is the Euclidean projection onto $K$, which is 1-Lipschitz. All queries up to $x_n$ have gradient $(c,0)$. Indeed, if preceding gradients have that value, the residual for this proposed projection is $(a-(1+\sum_{j<i}h_j)c,b)$ with first coordinate at least $a/2$. The inner product with $(c,0)$ is then at least $ac/2=pb^2$, no smaller than the inner products with the other vertices. The projection criterion proves the assertion inductively.

Every affine output has the form $(a-sc,b)$, where $s$ is the weighted sum of the cumulative step sizes. Testing the midpoint $w_0=(0,pb)$ of the nonzero vertices gives

$$
f_K(a-sc,b)\ge (p-p^2/2)b^2=p^2/2.
$$

Here $b^2=1/(1+4Dp)=p/(2-p)$. For equality that midpoint must maximize the quadratic on $K$. Since it is interior to an edge, the residual must be orthogonal to the edge, giving

$$
0=\langle (a-sc,(1-p)b),(c,-pb)\rangle =c^2(r+\beta-s).
$$

Conversely this orthogonality and the nonpositive product against $-w_0$ give the projection criterion. Thus all affine optima must have $s=r+\beta$. The endpoint with $t>\beta$ has $s=r+t$ and strictly loses on this instance alone. The affine bound is then attained by a convex average of the last two points. Adding unused coordinates realizes the same lower bound in any dimension at least two.

### Two scalar witnesses and the endpoint beyond the cutoff

One scalar witness per fixed output suffices to extend the minimax lower bound to dimension one. Let $T=r+\beta$. Use $\phi_\delta(0)=0$ with derivative $\phi_\delta'(z)=\min(z,\delta)$ and start at one. If $\delta\le1/D$, all prefix gradients and the final query gradient at $x_n$ equal $\delta$, so the affine output is $1-s\delta$. For $s\le T$ take $\delta=p^2\le1/D$. Since $1-Tp^2=(1+p^2)/2\ge p^2$, we obtain

$$
\phi_\delta(1-s\delta)=p^2/2+p^4(T-s).
$$

For $s\ge T$ choose $\delta=1/D$. Then $1-s/D\le-p$ and the gap is $(1-s/D)^2/2$. Both tests are strict away from $s=T$. The second test at $s=r+t$ gives the claimed endpoint lower bound for $t\ge\beta$.

For the matching upper bound use $f(x)\ge\Vert g\Vert^2/2$ and $\Vert x\Vert\ge\Vert g\Vert$ in (P). This gives $D\Vert g\Vert\le1$. At $z=x-\beta g$ we have $\Vert\nabla f(z)\Vert\le\sqrt{2f(z)}\le p$. The quadratic smoothness bound at $z$ therefore gives

$$
2f(x-tg)\le(p+(t-\beta)/D)^2=(t-1)^2/D^2.
$$

See [Tsai, Fatkhullin, Zhang and He, Lemma 3.1, (10), pp. 15–16](https://arxiv.org/pdf/2607.02053v1#page=15) for the asymmetric Huber lower bound and [Anonymous, Lemmas 1–2 and Proposition 3, pp. 8–10](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=8) for the related two-step argument.

## 3. Examples covered by (P)

Any positive prefix with $h_i\le1$ satisfies (P). The interpolation inequality between $x_i$ and $x_{i+1}$ gives

$$
f_i-f_{i+1}\ge \tfrac{h_i}2(\Vert g_i\Vert ^2+\Vert g_{i+1}\Vert ^2)+\tfrac{1-h_i}2\Vert g_i-g_{i+1}\Vert ^2.
$$

The gradient norms cannot increase, since adding the two interpolation inequalities yields $h_i\langle g_i-g_{i+1},g_i\rangle\ge\Vert g_i-g_{i+1}\Vert ^2$. Thus $f_i\ge f(x)+\sum_{j=i}^{n-1}h_j\Vert g\Vert ^2$. The interpolation inequality against the minimizer yields

$$
\Vert x_i\Vert ^2-\Vert x_{i+1}\Vert ^2\ge2h_i f_i+h_i(1-h_i)\Vert g_i\Vert ^2.
$$

Sum these inequalities and use $2\sum_{i\le j<n} h_i h_j=r^2+\sum_{i<n}h_i^2$ to obtain (P).

For unit steps, the optimal affine output is

$$
x_N-\frac{\sqrt{8N+1}-1}{4}g_{N-1}.
$$

At $N=10$ this is $3x_{10}-2x_9$ with worst gap $1/50$. Compare [Luner–Grimmer, §4, Fig. 2 and Table 2, pp. 14–15](https://arxiv.org/pdf/2402.12493v4#page=14), where truncating a numerically optimized vector to its last two components gave a worse bound. Reoptimizing those two coefficients suffices. This conclusion is specific to the objective gap.

## 4. An exact characterization of the prefix hypothesis

Here all quantifiers over instances include every finite dimension. The proof uses unrestricted dimension. For every prescribed positive prefix of total length $r$, the following are equivalent.

1. The prefix is primitive in the sense of [Zhang and Jiang, Definition 2.7](https://arxiv.org/pdf/2410.12395v2#page=5), taken in unrestricted dimension.
2. The potential bound (P) holds for every instance.
3. The worst gap of the endpoint with final step $\beta$ equals the Huber benchmark $B(r+\beta)$.
4. Every history satisfies

$$
\Vert x_0\Vert ^2\ge\Vert x-(r+2)g\Vert ^2+4D u_n,\qquad u_i=f_i-\Vert g_i\Vert ^2/2.\tag{P'}
$$

[Grimmer–Shu–Wang, Proposition 6, p. 23 and its proof on pp. 31–32](https://arxiv.org/pdf/2410.16249v2#page=23) already relate assertions 1 and 2 under their extra product condition. Their argument for that part uses a semidefinite dual certificate and also works without the product condition. We include a direct translation argument to handle assertion 4. The first implication drops nonpositive terms, and the second was proved in §1. We prove the remaining two.

**The sharp endpoint forces (P').** The reason for introducing the planar instance in §2 is that a maximizing history can force a *specific* dual choice in the interpolation envelope. By [history.md, Proposition 1](history.md), the worst value at $z=x-\beta g$ is the minimum over a single common probability vector $b'$ of the maximum over normalized histories of

$$
Q(H,b')=\sum_{i=0}^n b'_i u_i+\frac12\left\Vert z-\sum_{i=0}^n b'_i y_i\right\Vert ^2, \qquad y_i=x_i-g_i.
$$

The remaining probability $q=b'_\star$ belongs to the zero minimizer. Compactness gives attainment. Under assertion 3 the minimizing vector satisfies $Q(H,b')\le p^2/2$ for all histories.

Use the history of §2. All recorded gradients are $(c,0)$, so $u_i=c(a-(1+\sum_{j<i}h_j)c)$ and $u_n=pb^2$ is the unique minimum at the last query, by positivity of the prefix steps. All $y_i$ have second coordinate $b$. Hence

$$
Q(H,b')\ge(1-q)pb^2+q^2 b^2/2 =p^2/2+b^2(q-p)^2/2.
$$

Equality forces $q=p$ and $b'_n=1-p$. This is consistent with the first-coordinate residual vanishing, since $a-(r+\beta)c=(1-p)a/2$. The common vector is now determined on every history. Substitution yields

$$
Q(H,b')=(1-p)u_n+\frac{p^2}{2}\Vert x-(r+2)g\Vert ^2
$$

because $\beta-1=pD$. Divide the bound by $p^2/2$ and use $2Dp^2=1-p$. This proves (P') at unit radius. Scaling vectors and gradients by the same factor and values by its square yields (P') for all radii, including zero by stationarity.

**Recovering the primitive inequality.** Write $U_i=\langle g_i,x_i\rangle-f_i-\Vert g_i\Vert ^2/2\ge0$. The right side of (P') expands to the right side of (P) minus $2(r+2)U_n$. With our orientation of the slacks, the precise primitive inequality is

$$
\Vert x_0\Vert ^2\ge\Vert x\Vert ^2+2r f(x)+rD\Vert g\Vert ^2+ 2\sum_{i<n}h_iU_i.\tag{Z}
$$

This is [Zhang and Jiang (2.5)](https://arxiv.org/pdf/2410.12395v2#page=5) multiplied by two, since their $Q_{i,\star}=-U_i$.

Suppose first that $g_0,\ldots,g_n$ are linearly independent. Solve $\langle d,g_i\rangle=-U_i$ simultaneously. Translate all finite $x_i$ by $d$, leave their values and gradients unchanged, and keep the minimizer fixed. The updates persist. All finite-pair interpolation inequalities depend only on differences and all slacks against the minimizer are now zero in one orientation and unchanged in the other. The translated data therefore have a smooth convex interpolant by [Taylor, Hendrickx and Glineur, Theorem 4](https://arxiv.org/pdf/1502.05666v6#page=10). Apply (P') to this interpolant. As the translated $U_n$ vanishes, we get (P) on the translated data. But

$$
\Vert x_0+d\Vert ^2-\Vert x+d\Vert ^2 =\Vert x_0\Vert ^2-\Vert x\Vert ^2-2\sum_{i<n}h_iU_i.
$$

This gives exactly (Z) on the original history.

For dependent gradients take an orthogonal direct sum with an arbitrarily small multiple of a full-rank history. Such a history comes from a diagonal quadratic with $n+1$ distinct positive eigenvalues at most one and a start with every component nonzero. Independence of the gradients follows from evaluating the degree $0$ through $n$ polynomials $\prod_{j<i}(1-h_j s)$ at the eigenvalues, after removing the common nonzero eigenvalue and start factors. The direct sum is admissible by using the sum of the functions on orthogonal blocks and scaling the second function as $\varepsilon^2 f_2(z/\varepsilon)$. Its gradients are independent for every $\varepsilon>0$. Apply (Z), then send $\varepsilon$ to zero. All terms converge, proving (Z) in general.

The equivalence gives a necessary and sufficient test using the single terminal step $\beta$. The cited concatenation results supply sufficiency for their classes. This equivalence does not decide whether averaging improves a nonprimitive prefix followed by a general last step.
