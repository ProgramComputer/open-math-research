# Directed review of the gradient-norm counterexample

**Verdict, 26 December 2026.** I find no mathematical gap in either repair. Both give a counterexample to the gradient-norm part of Conjecture 1 with three steps. The repair that preserves dimension also works in each fixed dimension at least three and with the short prefixes specified below. This is an independent, directed, agent-assisted mathematical review. It is not blind. I wrote a separate Lean specification and an exact arithmetic checker. My Lean check covers the specification only. This report makes no claim about theorem verification, independent kernel replay or novelty.

## Source and specification

I read the rendered pages of Anonymous, [*When averaging beats the last gradient iterate*](https://doi.org/10.5281/zenodo.25459872), version 0.1.0-candidate, 20 December 2026, §2 and Table 2 on p. 4 and §15, Conjecture 1 on p. 19. For every positive schedule of length $N\ge1$, the norm part asks whether

$$
\inf_{\sigma\in\Delta_N} W_\infty(\sigma)<W_\infty(e_N)
\quad\Longleftrightarrow\quad
W_\infty(e_N)>(1+\textstyle\sum_i h_i)^{-2}.
$$

The supremum includes all finite dimensions $d\ge1$. A single vector of weights must apply to every instance. The counterexample makes the right side true and the left side false for $L=R=1$ and $h=(14/9,11/6,978/719)$. One pair of positive constants suffices. The substitution $F(z)=(f(o+Rz)-f(o))/(LR^2)$ also transfers the normalized problem in both directions for any $L,R>0$.

I prepared `NQuestion.lean` using the common definitions in `GQuestion.lean` and `GBase.lean`. I checked the elaborated definitions of `Stationarity.GapsNorm`, `Score`, `BestScore`, `Benchmark` and `Conjecture` with Lean 4.37.1. The quantification over finite dimensions occurs inside the attainable set. `Run` constrains exactly the first $N$ steps, and `Output` uses the $N+1$ positions. The score evaluates the gradient at the weighted point. The infimum over the simplex occurs outside the score.

The shared `SmoothConvex` definition is equivalent to the source assumptions. A supporting linear functional at every point implies convexity by applying the support at a convex combination to its two endpoints. Opposite support inequalities and the Lipschitz bound give

$$
0\le f(x+v)-f(x)-G(x)\cdot v
\le (G(x+v)-G(x))\cdot v\le L\Vert v\Vert ^2.
$$

Thus $G$ is the gradient. The converse is the first-order convexity inequality. In particular $G(o)=0$ at the prescribed minimizer. A constant function gives a feasible run. Since $\Vert x_{i+1}-o\Vert \le(1+h_i)\Vert x_i-o\Vert $, each weighted point has gradient norm at most $LR\prod_i(1+h_i)$. The norm set is nonempty, nonnegative and bounded, so continuity and monotonicity of squaring imply $\sup \Vert G(z)\Vert ^2=(\sup\Vert G(z)\Vert )^2$. This justifies dividing the supremum of `GapsNorm` by $L^2R^2$ as in Table 2. The scores are nonnegative and the simplex contains the endpoint, so the infimum is well defined too.

## Rebuilding the certificates

I used only the two JSON files for the computations. I did not use the producer's programs. From the directory containing `norm-lower.json` and `norm-upper.json`, run the following with Python 3.10 or newer.

```sh
python3 -B review/independent.py .
```

The last line should read `PASS`. The [full output](independent.txt) records the exact rational margins from Python 3.13.5. The [independent program](independent.py) uses standard library fractions throughout.

Write $g_i$ for the gradient, $f_i$ for the value, $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert ^2/2$ and $v_i=g_i\cdot y_i-u_i$. Include the minimizer with all data zero. The ordered slack is

$$
I_{ij}=f_i-f_j-g_j\cdot(x_i-x_j)-\Vert g_i-g_j\Vert ^2/2.
$$

For finite interpolation, subtract the tangent of site $j$ from $f$. The resulting function has minimum zero at $x_j$. Taking a unit gradient step from $x_i$ decreases its value by at least half the squared gradient norm, by integration of the Lipschitz bound. This proves necessity of each $I_{ij}\ge0$. Conversely the inequalities make $g_i$ a subgradient of $P(y)=\max_j(g_j\cdot y-v_j)$ at $y_i=x_i-g_i$. Minimizing $P(y)+\Vert x-y\Vert ^2/2$ gives the prescribed points, values and gradients. Indeed $x-y\in\partial P(y)$ characterizes the unique minimizer. Monotonicity of $\partial P$ makes $x\mapsto x-y$ 1-Lipschitz. Using the minimizing $y$ as a competitor at a nearby $x$ gives a tangent upper error at most half the squared displacement, and the subgradient inequality gives the matching lower support. This proves differentiability and convexity. The zero site gives a minimizer. Scaling points and gradients by the same positive factor and values by its square preserves these inequalities and the trajectory.

The checker reconstructs the four points from the initial point and successive steps. All 20 distinct ordered inequalities hold, with 12 strict. The terminal point and gradient are $(1,0,0)$, and all intercepts vanish. With $S=\sum_i h_i$, $D=1+S$ and $B=D^{-2}$, the checker finds $0<\Vert x_0\Vert ^2<D^2$. Scaling to the unit ball proves $U>B$ for the endpoint supremum $U$.

For the upper certificate I checked nonnegativity and exact flow balance on all five sites. In the sum of $I_{ij}=(g_i-g_j)\cdot(x_i-g_i)-v_i+v_j$, the intercepts therefore cancel. Setting $k=g_3$, $K=\Vert k\Vert ^2$, $G_i=\Vert g_i\Vert ^2$ and $E=G_0-K+\sum_{i<3}\Vert g_i-k\Vert ^2$, I expanded

$$
(B+a\epsilon)\Vert x_0\Vert ^2-K-a E-\sum_{i,j}\lambda_{ij} I_{ij}
$$

in one coordinate of $x_0,g_0,g_1,g_2,g_3$. I halved the mixed monomial coefficients to form the symmetric matrix and computed all five leading minors by the Leibniz formula. They are strictly positive, proving positive definiteness. Summing over coordinates proves the desired nonnegative form in any finite dimension.

Opposite interpolation inequalities imply $\Vert g_i-g_j\Vert ^2\le(g_i-g_j)\cdot(x_i-x_j)$. Thus $G_i-G_{i+1}\ge(2/h_i-1)\Vert g_i-g_{i+1}\Vert ^2\ge0$ and $E\ge0$. With $\epsilon=1/500$, $a=384003/10^{13}$ and $q=3/40$, the proposed shorter bound follows directly.

$$
K+aE\le (B+a\epsilon)\Vert x_0\Vert ^2\le B+a\epsilon,
\qquad U\le B+a\epsilon<(D-q)^{-2}<1/25.
$$

The strict numerical comparisons were checked exactly. If $K>B$, then $E<\epsilon$. The longer bound through $k\cdot x_0$ is also valid.

## The two repairs

For $K>B$ use $k\cdot g_j\ge K-\Vert g_j-k\Vert ^2/2>0$. Summing the step identities gives $k\cdot x_0\ge DK-\epsilon$, since $k\cdot x_3\ge K$ and $h_j<2$. This yields $x_0\cdot g_j>1/D-\epsilon-\sqrt{\epsilon}>11/100$. Further,

$$
2(g_j-k)\cdot g_l=G_j-K+\Vert g_l-k\Vert ^2-\Vert g_j-g_l\Vert ^2\le E
$$

for $j,l<3$, and the bound also holds for $l=3$. Finally $k\cdot(y_j-y_3)\ge K$ by expansion, since $h_j>1$ and the remaining step contributions are positive. Hence $u_j\ge u_3+K$.

Set $s_i=\sum_{l<i} h_l$, $\mu_j=\sum_{i\le j}\sigma_i$, $\tau=\sum_{j<3}h_j\mu_j$ and $d=\sum_{j<3}h_j\mu_jg_j$. Summing the step equations gives the output $x_3+d$. All $h_j$ are positive, so $\tau=0$ occurs precisely at $e_3$. For $\tau\ge q$, the Huber example works because $0\le\tau\le S$ and the clipped derivative never exceeds $1/(D-\tau)$. One may even use the fixed threshold $1/(D-q)$ throughout this range. With that threshold the output is at least $1-(S-\tau)/(D-q)\ge1/(D-q)$. Thus its squared gradient strictly exceeds $U$.

Suppose $0<\tau<q$. The output query must be distinguished from the final iterate. Only the three inputs require gradients for the run. Both repairs prescribe a fourth gradient at the weighted output and impose all interpolation comparisons with that site and the minimizer.

**Extra scalar coordinate.** Translating the three inputs by $-d$ and their values by $-k\cdot d$ leaves every input pair and every input-to-output inequality unchanged. The input-to-zero slacks remain positive because $u_j\ge K>q/5$ and $\Vert k\Vert <1/5$. Each reverse slack from zero or the output loses at most $\epsilon\tau/2$. The auxiliary gradients are $C$ at inputs and zero at output and minimizer, with $C^2=\tau/200$. The scalar output is $\tau C$, distinct from the final scalar position zero. Input-to-zero and input-to-output slacks are $(S-s_j-h_2)C^2\ge0$. The reverse slacks are $(h_2-1)C^2$ and $(h_2-1-\tau)C^2$, both larger than the possible loss. All other auxiliary slacks vanish. The initial squared norm is at most $1-(22/100-q-S^2/200)\tau<1-\tau/50$, so dilation gains a factor $1/(1-\tau/50)$ in squared norm. This argument permits the ambient dimension to increase by one.

**Same dimension.** Let $\rho=1/20$, $b=11/10000$, $r=1-\rho\tau$, $w=d+\rho\tau k$ and $T=\rho\tau u_3+b\tau$. Translating all inputs by $-w$ produces output $x_3-\rho\tau k$ with lifted point $y_3$ when its new gradient is $rk$. With $v'_3=rv_3$ and $v_j'=v_j-(g_j-k)\cdot w+T$, every input pair is unchanged. The zero comparisons at the output scale by $r$. At inputs $v_j'\ge0$ and $u_j'\ge ru_3+K-k\cdot w-b\tau>0$. Expanding the other two comparisons gives

$$
I_{3j}'-I_{3j}=b\tau-(g_j-k)\cdot w,
\qquad
I_{j3}'-I_{j3}=\rho\tau[k\cdot(y_j-y_3)-k\cdot w]-b\tau.
$$

Both are positive. In fact $G_j\le K+\epsilon<(21/100)^2$ implies $\Vert w\Vert <\tau/4$, $k\cdot w\le\tau/20$, and the previous dot product estimates give $(g_j-k)\cdot w\le(1+\rho)\epsilon\tau/2$. The checker verifies $(1+\rho)\epsilon/2<b<\rho(1/36-q/20)$. Since $x_0\cdot w\ge11\tau/100$, the new initial squared norm is at most $1-\tau/5$. Dilation gains a factor $r^2/(1-\tau/5)>1$ in squared norm after the decrease in the output gradient. Alternatively, dilation by $1+\tau/10$ suffices because $(1+\tau/10)^2(1-\tau/5)\le1$ and $(1+\tau/10)r>1$.

In either argument the gain depends on the **fixed weights** and is uniform among histories with $K>B$. These histories still have supremum $U$, since $U>B$. Hence every nonendpoint rule has score strictly above $U$. The endpoint itself belongs to the simplex, giving infimum $U$ without any assumption of attainment by a worst instance.

## Short positive prefixes

I also checked the longer-horizon argument in `direct.md`. For any finite positive prefix of total $\delta\le10^{-14}$, use the three-step lower data starting at $p$ with gradient $g$. A new site $p+t g$ with the old first gradient and intercept changes each outgoing slack by $t(g-g_i)\cdot g\ge0$, while incoming slacks are unchanged. Comparisons among new sites are equalities. The checker verifies each slope and both endpoint bounds for the convex function $\Vert p+t g\Vert ^2$ on $[0,10^{-14}]$. Thus $U>B\ge(D+\delta)^{-2}$ still holds.

For any instance, expanding the squared norm at each step gives $\Vert x_{i+1}\Vert ^2\le\Vert x_i\Vert ^2-h_i(2-h_i)G_i$, so the tail starts in the unit ball. The same upper certificate applies there, and even $B+a\epsilon<(D+10^{-14}-q)^{-2}$. For the near-output repair use all input indices and the actual final output site. Every prefix point differs from the first tail point by at most $\delta$, and its gradient differs by at most $\delta$ too. Replacing any prefix index by the first tail index therefore costs at most $2\delta$ in the initial projection, $3\delta$ in $(g_i-k)\cdot g_j$ and $2\delta$ in $k\cdot(y_i-y_N)$. The middle estimate uses $\Vert g_i-k\Vert \le2$ and $\Vert g_j\Vert \le1$. The checker verifies the resulting strict margins, in particular

$$
(1+\rho)(\epsilon/2+3\delta)< b < \rho(1/36-2\delta-q/20).
$$

The repair and dilation now apply to the entire trajectory. The lower example embeds in every dimension at least three, and the second repair preserves the dimension. This gives examples for each horizon $N\ge3$. It leaves the fixed dimensions one and two outside the scope of this construction.

## Reviewed versions

The following SHA-256 digests identify the inputs to this directed review. The two arguments were reviewed as drafts. They need not be the final manuscript.

| File | SHA-256 |
| --- | --- |
| Source PDF | `c2a555831b9c1f5b448dd6f02dd5d6354b5116a6d8a6617d4ddc309e26d1b6cd` |
| `proof.md` | `0eb5a2697d457eea5d9bc5d615980753bbd9549ddf54e370b4d580aba913d7d3` |
| `direct.md` | `bbc0b71d378a907c5d79246b3f63e8fa9ec9066be5b1053a6ad3dd0c2af7840a` |
| `norm-lower.json` | `b84cd78b6ab0b6dc869cf9cab939b8a91362b1d7fd35e1d4fbb7e930e218aa94` |
| `norm-upper.json` | `23b83fe41469546390bb662fdd80a09d47c325f2e5d8a1df28ca9ce0d75074ed` |
| `NQuestion.lean` | `d9a9bc59e8691e72612111e85c8265c0fbbb04d339a71e7d226b4a736b2947f6` |
