# Independent review of the three-step objective-gap counterexample

**Mathematical pass, 26 December 2026.** The proposed counterexample refutes the objective-gap part of Conjecture 1 over all finite dimensions. The same schedule gives a counterexample in each fixed dimension at least three. I found no gap in the argument. This result leaves dimensions one and two and the gradient-norm question undecided.

This was a directed, agent-assisted review. I received the candidate schedule, the site convention, the two JSON files and the proposed bounds. I adapted my independent checker for an earlier five-step proposal. I used no solver, producer’s checker or proposed Lean proof. Blind review, novelty screening and formal verification are separate tasks.

## Original question

I checked the question against the following primary sources. The local PDFs matched the public downloads. The anonymous paper also matched the checksum in its Zenodo record.

* Anonymous, [*When averaging beats the last gradient iterate*](https://doi.org/10.5281/zenodo.25459872), version 0.1.0-candidate, 20 December 2026, [§2 and Table 2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) and [§15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). This is the explicit unrestricted-dimension target. The finite three-step tests in §15 left open the possibility of a counterexample.
* Alan Luner and Benjamin Grimmer, [*On Averaging and Extrapolation for Gradient Descent*](https://doi.org/10.1287/moor.2024.0449), [arXiv v4, 28 May 2025, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12). The prose before Conjecture 3.3 asks about improving the actual endpoint worst case. The displayed conjecture asks for a stricter comparison with the benchmark. I checked the arXiv text for this distinction.

Set $L=R=1$. Take any positive finite Euclidean dimension, a differentiable convex function $f$ on the entire space with 1-Lipschitz gradient, a minimizer and a start within distance one of it. We can shift the minimizer to the origin and the minimum value to zero. Use the prescribed schedule

$$
h=(14/9,24/11,12/11),\qquad x_{i+1}=x_i-h_i\nabla f(x_i).
$$

For fixed nonnegative weights $\sigma_0,\ldots,\sigma_3$ of sum one, let $A(\sigma)$ be the supremum of $f(\sum_{i=0}^3\sigma_i x_i)$ over those instances. Write $U=A(e_3)$ for the endpoint supremum. The paper uses the normalized score $2A(\sigma)$ with benchmark $2B$. Since $\sum_i h_i=478/99$, we get

$$
B=\frac{1}{2+4\sum_i h_i}=\frac{99}{2110}.
$$

The implication from $U>B$ to $\inf_\sigma A(\sigma)<U$ fails. I verified a lower value $P>B$ and a universal inequality for each earlier iterate. Together they force a strict increase above $U$ whenever any earlier weight is positive.

## Reproduction

Use Python 3.9 or later. From this review directory, with both JSON files in its parent, run

```sh
python3 check.py
```

If the input files are elsewhere, supply their directory as the sole argument. [The checker](check.py) uses standard-library integers and rational numbers. My run with Python 3.13.5 passed 25 ordered interpolation comparisons, three flow balances and 15 positive leading minors. It returned $40/20093741$ as a lower bound on the unnormalized increase per unit of earlier weight. With Python optimization enabled, it also rejected each of three altered copies. I changed one gradient coordinate, multiplied one tilt by 100, and increased one flow weight by one in separate tests.

The reviewed SHA-256 digests are

```text
ea6aa1d4487a2f831c8ec4fd4ad573bc29b9524c3463e67acdc050009e285bd6  coordinates.json
225c89afa3fbb1ea6a1914e783105f077e3b941c514aa51066e8f25a3a9c3f58  dual.json
```

## 1. The lower value is attainable

I divided the step integers in `coordinates.json` by 99 and the start, gradients and function values by $10^7$. Starting at $(1,0,0)$, the three prescribed updates determine the remaining points. Site 4 denotes the minimizer with $x_4=g_4=0$ and $f_4=0$. Define

$$
Q_{ij}=\langle g_j,x_i-x_j\rangle+\tfrac12\Vert g_i-g_j\Vert ^2,
\qquad S_{ij}=f_i-f_j-Q_{ij}.
$$

All 25 slacks are nonnegative. The smallest off the diagonal is $S_{32}=355679509/2200000000000000$. The endpoint value is $P=f_3=1173/25000$, giving $P-B=3/5275000$. I obtained the same results by dropping the last two coordinates of every vector in the earlier five-dimensional witness and by checking the final three-dimensional file directly. Dropping a further coordinate fails at $(0,2)$.

To show that a function realizes these samples, put

$$
H_i(u)=\langle x_i,u\rangle-f_i+\tfrac12\Vert u-g_i\Vert ^2,
\qquad H(u)=\max_i H_i(u),
\qquad F(x)=\max_u\bigl(\langle x,u\rangle-H(u)\bigr).
$$

The checker verifies $S_{ij}=H_j(g_j)-H_i(g_j)$, so $H(g_j)=H_j(g_j)$ at every site. The maximum defining $F$ exists since $H$ is continuous and $H(u)\ge H_4(u)=\Vert u\Vert ^2/2$. Subtracting $\Vert u\Vert ^2/2$ from $H$ leaves a maximum of affine functions. Thus $H$ is 1-strongly convex and the maximizer $p(x)$ is unique. In particular,

$$
H(v)\ge H(p(x))+\langle x,v-p(x)\rangle+\tfrac12\Vert v-p(x)\Vert ^2.
$$

Indeed, apply strong convexity to $H(u)-\langle x,u\rangle$ at $(1-t)p(x)+tv$. Bound the value there below by the minimum at $p(x)$, divide by $t>0$ and let $t$ decrease to zero. Apply the resulting inequality with $v=p(y)$, swap $x,y$ and add to get

$$
\Vert p(x)-p(y)\Vert ^2\le\langle x-y,p(x)-p(y)\rangle.
$$

Cauchy–Schwarz gives the 1-Lipschitz property of $p$. The function $F$ is convex as a supremum of affine functions. Substituting both maximizers bounds $F(y)-F(x)-\langle p(x),y-x\rangle$ between zero and $\langle p(y)-p(x),y-x\rangle\le\Vert y-x\Vert ^2$. Hence $F$ is differentiable with gradient $p$.

Finally, $\langle x_i,u\rangle-H(u)\le f_i-\Vert u-g_i\Vert ^2/2$, with equality at $u=g_i$. Thus $F(x_i)=f_i$ and $\nabla F(x_i)=g_i$. Site 4 gives a global minimizer at zero. This proves $U\ge P$.

## 2. The upper inequalities hold in every dimension

For any admissible instance, use the same site labels with $f_i=f(x_i)$ and $g_i=\nabla f(x_i)$. The gradient vanishes at the minimizer. For each $j$, the convex function $q(x)=f(x)-\langle g_j,x\rangle$ is minimized at $x_j$. Integrating its 1-Lipschitz gradient bound on the segment from $x_i$ to $x_i-\nabla q(x_i)$ gives

$$
q(x_j)\le q(x_i-\nabla q(x_i))\le q(x_i)-\tfrac12\Vert \nabla q(x_i)\Vert ^2.
$$

This proves $S_{ij}\ge0$ for all ordered pairs.

For each record $k=0,1,2$ of `dual.json`, divide the listed weights by $D$ to obtain $\lambda_{ij}$ and put $\gamma_k=s/D$. The checker verifies that the weights are nonnegative and that outgoing minus incoming flow is $e_4-e_3$. Set $Y=f_3-f_4$ and $a_k=\langle g_3,x_k-x_3\rangle$. Then

$$
B\Vert x_0\Vert ^2-Y+\gamma_k a_k
=\sum_{ij}\lambda_{ij} S_{ij}
+\left(B\Vert x_0\Vert ^2+\gamma_k a_k+\sum_{ij}\lambda_{ij} Q_{ij}\right).
$$

The parenthesized form is a sum over Euclidean coordinates. For one coordinate, substitute $x_i=x_0-\sum_{t<i}h_tg_t$ for $i\le3$ and $x_4=g_4=0$. This yields a homogeneous quadratic in the five scalars $(x_0,g_0,g_1,g_2,g_3)$. The checker recovers its symmetric matrix by evaluating the form on basis vectors and their pairwise sums. It clears denominators by a positive factor and computes every leading principal minor by the determinant permutation formula.

| $k$ | $\gamma_k$ | Matrix multiplier | Positive leading minors |
| --- | --- | --- | --- |
| 0 | $36619/10^7$ | $208890000000$ | 5 of 5 |
| 1 | $2571/10^7$ | $417780000000$ | 5 of 5 |
| 2 | $2856930/10^7$ | $417780000000$ | 5 of 5 |

Sylvester’s criterion proves positive definiteness in each case. Summing over all coordinates and applying the initial radius bound proves $Y-\gamma_k a_k\le B$ for each $k<3$.

## 3. The endpoint is uniquely optimal

The score sets are nonempty and bounded. The zero function gives an instance. Since $\nabla f(0)=0$, every iterate and every convex average has norm at most $\prod_i(1+h_i)$. Smoothness gives $f(z)-f(0)\le\Vert z\Vert ^2/2$.

Fix an admissible weight vector and put $\alpha=\sum_{k<3}\sigma_k/\gamma_k\ge0$. For every instance the tangent at $x_3$ gives

$$
A(\sigma)\ge f\left(\sum_i\sigma_i x_i\right)-f_4
\ge Y+\sum_{k<3}\sigma_k a_k
\ge (1+\alpha)Y-\alpha B.
$$

Thus $(A(\sigma)+\alpha B)/(1+\alpha)$ bounds all endpoint gaps from above. Taking their supremum yields

$$
A(\sigma)-U\ge\alpha(U-B)
\ge\frac{(1-\sigma_3)(P-B)}{\max_k\gamma_k}
=\frac{40(1-\sigma_3)}{20093741}.
$$

No attainment of $U$ is required. Every nontrivial average is strictly worse, and the endpoint itself is feasible. Thus $\inf_\sigma A(\sigma)=U>B$. For each fixed $d\ge3$, apply the same proof with the lower function on the first three coordinates and ignore the others.
