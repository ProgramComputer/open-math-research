# Independent review of the final-step cutoff

Agent-assisted mathematical review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. I reviewed the [prefix argument](prefix-affine.md) independently, with authorship visible. I did not develop the submitted proof. The initial draft had SHA-256 `c09f136a035c49c11f32b5326255172c6b9ef03c9be43f4f00295afa564b9c86`. The extension at the end arose during this review. No Lean or Rocq verification, priority finding or review of a full resolution is claimed.

**Verdict.** The original argument passes for positive steps, including the empty prefix. Its cutoff and optimal fixed output values hold in unrestricted dimension and in each fixed dimension at least two. The four-way characterization of the prefix is correct with the universal dimension quantifier in §4. This is a partial result. It does not decide the converse for general nonprimitive prefixes.

## Claim and prior work

I checked the objective-gap statement in [Anonymous, v0.1.0-candidate, §§2 and 15, pp. 4 and 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19), [release DOI](https://doi.org/10.5281/zenodo.25459872). The relevant question compares the best fixed convex average with the **actual worst endpoint** when this endpoint exceeds the Huber benchmark. The release uses twice the normalized gap in the draft.

[Luner and Grimmer, arXiv v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12), [journal DOI](https://doi.org/10.1287/moor.2024.0449), discuss that converse in prose. The display in their Conjecture 3.3 instead asks for strict improvement over the benchmark. The result here gives no such improvement. Their Lemma 3.1 and Theorem 3.1 on pp. 8 and 11 supply the Huber obstruction and uniqueness for averaging in the equality case. [Anonymous, Proposition 1(ii), p. 7](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=7) identifies averaging the last two points with shortening the final step.

I used the following preprint versions for equation numbers. I checked the journal references as bibliographic records only.

* [Zhang and Jiang, arXiv v2, pp. 3–6](https://arxiv.org/pdf/2410.12395v2#page=3), [journal DOI](https://doi.org/10.1137/25M173898X). In (2.1b) the sign is $Q_{i,\star}=-U_i$. In Definition 2.7 the weights are the step vector with one zero appended. Multiplying (2.5) by two after normalization therefore gives exactly (Z), with **positive** $2\sum_{i<n}h_i U_i$ on the right. Their nonnegative schedules include the positive prefixes considered here. Example 2.10 gives the empty dominant suffix. Theorem 3.2 at $(r,0)$ and Theorem 2.6 give the stated upper bound at $\beta$.
* [Grimmer, Shu and Wang, arXiv v2, Definition 3, (5), pp. 5–7](https://arxiv.org/pdf/2410.16249v2#page=5), [journal DOI](https://doi.org/10.1287/moor.2024.0764). With $\eta=1/D$ and $D=1+r$, the coefficients after multiplying by $2/\eta^2$ are $(1-\eta)/\eta^2=rD$ for the squared gradient and $2(1-\eta)/\eta=2r$ for the gap. Their definition separately requires $\prod_{i<n}(h_i-1)=\eta$, with no square or absolute value. A nonempty unit prefix already distinguishes the two hypotheses. Definition 4 and Theorem 1 with rates $(1/D,1)$ give $1+(\sqrt{1+8D}-1)/4=\beta$.
* [Their Proposition 6, p. 23](https://arxiv.org/pdf/2410.16249v2#page=23) assumes $n>0$ and that product equality. Its history inequality is the slack of (Z) after using $x_0-x=\sum_{i<n}h_i g_i$. Indeed, $2\sum_{i<n}h_i\langle g_i,x_0\rangle-\Vert x-x_0\Vert ^2=\Vert x_0\Vert ^2-\Vert x\Vert ^2$. The [proof on pp. 31–32](https://arxiv.org/pdf/2410.16249v2#page=31) uses only the sum formula for $\eta$ in this equivalence. The required tightness in their Lemma 11 follows already on the zero function. The zero diagonal for the initial displacement forces a zero row in the positive semidefinite residual of (24), fixing the multipliers of $Q_{\star,i}$ at $h_i$ for $i<n$ and zero for $i=n$. In the penultimate expansion on p. 32 the coefficient of $\langle g_i,x_\star-x_i\rangle$ should be two by (16). Their final line and the draft's independent translation argument use the correct coefficient.

## Certificate and witnesses

After removing the three slacks and the square involving $x$ in §1, the residual on $(g,v)$ has matrix entries

$$
M_{11}=A+2\lambda-\lambda^2,\quad M_{12}=B_0-(1+Q)\lambda+\lambda^2,\quad M_{22}=r+Q-(Q-\lambda)^2.
$$

Here $M_{11}+M_{12}=A+B_0-(Q-1)\lambda=0$ and $M_{11}+2M_{12}+M_{22}=A+r+Q-Q^2+2B_0=0$. Thus the residual is $M_{11}\Vert g-v\Vert ^2$. The slacks have nonnegative coefficients because $0<A+B_0<Q(Q-1)$ and $Q>1$. The remaining factor is

$$
M_{11}=(r+\lambda)\frac{r+3t-2t^2}{r+2t}.
$$

It is nonnegative through $t=\beta$ and zero there. The denominator remains positive even for the empty prefix $r=0$. A supplementary rational check evaluated the scalar identity on the full grid $r=0,\ldots,4$, $t=1,\ldots,5$, $x,g,v\in\lbrace 0,1,2\rbrace$ and $f(x),F\in\lbrace 0,1\rbrace$. All 2,700 equalities passed. Multiplication by $(Q-1)^2$ gives degree at most four in each of $r,t$, at most two in each vector coordinate, and at most one in each value, so these tests also determine the polynomial identity.

For the shorter-step witness put $\delta=1/(1+2r+2t)$. The final point is $(1+\delta)/2>\delta$ and all earlier points are strictly larger. The function with derivative $\min(s,\delta)$ is increasing and affine on the whole visited interval. Its endpoint gap is $\delta/2$, and positive weight on any earlier point increases the gap strictly. Since the prefix has no dependence on $t$, the upper bound at $\beta$ applies to $x-\beta g$ for every prescribed $t>0$.

For §2, let $T=r+\beta$. Factoring $D=(\beta-1)(2\beta-1)$ gives $p=1/(2\beta-1)$, $2Dp^2=1-p$, $D(1+p)=T$ and $p^2=(1+2T)^{-1}$. Completing the square makes the unique maximizer in $f_K$ the projection onto the triangle. Its variational inequality gives nonexpansiveness. Comparing the maximizers at $z$ and $z+d$ bounds the error after subtracting the projected linear term between zero and $\Vert d\Vert ^2$, proving differentiability. The zero vertex guarantees a zero minimum. At each query the residual has inner product at least $ac/2=pb^2$ with $(c,0)$, at most $pb^2$ with $(-c,2pb)$ and zero with the origin. This proves the gradient claim through the final query.

Writing $s=\sum_{i=0}^N\sigma_i\sum_{j<i}h_j$, the midpoint test gives $p^2/2$ because $b^2=p/(2-p)$. The projection condition along the edge is $ac-sc^2-p(1-p)b^2=c^2(T-s)=0$. In the remaining vertex direction the product is $-p(1-p)b^2<0$. Thus equality on this instance holds exactly at $s=T$. The lower bound needs only positivity. The conclusion about **optimal** affine weights uses (P) to match that lower bound. The endpoint is optimal among convex averages exactly for $t\le\beta$ and among affine outputs exactly at $t=\beta$. For $t>\beta$ the fixed pair $(1-\beta/t,\beta/t)$ achieves the affine optimum and is convex. No uniqueness of affine weights follows.

For §3, summing the two directed interpolation inequalities gives $\Vert g_i\Vert ^2-\Vert g_{i+1}\Vert ^2\ge(2/h_i-1)\Vert g_i-g_{i+1}\Vert ^2$. When $0<h_i\le1$ all extra coefficients used in the distance telescope are nonnegative. The coefficient of $\Vert g\Vert ^2$ after summation is $r^2+\sum h_i^2+r-\sum h_i^2=rD$. For unit steps $r=N-1$. At $N=10$ this gives $\beta=3$ and the gap $1/50$. The predicted optima at $N=5,10,15,20,25$ round to $0.0365,0.0200,0.0139,0.0107,0.0087$, agreeing with [Luner and Grimmer, Table 2, pp. 14–15](https://arxiv.org/pdf/2402.12493v4#page=14). Their two-coefficient test used $(-2.3493,3.3493)$ and reported $0.02473$. The new pair $(-2,3)$ answers this specific comparison for the objective gap.

## Necessity in unrestricted dimension

The move to a common probability vector is justified. For fixed output, [the history envelope](summary.md#an-equivalent-test-which-only-uses-the-history) is an exact maximum over interpolants. Its upper bound follows by applying smoothness at $x_i$ to $y_i+z-\sum b'_j y_j$ and averaging by convexity. For attainment take the lower convex hull of the lifted data with the upward ray and its quadratic envelope. The prescribed lifted supports certify interpolation, including the zero minimizer. The history Gram set is compact by the trajectory bounds and convex in unrestricted dimension. The expression $Q(H,b')$ is affine in these data, continuous and convex in $b'$ on the compact simplex. Thus the fixed-output case of [Proposition 1](history.md) gives one minimizing vector for all histories. A prescribed small rank would obstruct this argument.

On the planar history, $u_n=pb^2$ and $u_i-u_n=c^2\sum_{j=i}^{n-1}h_j>0$ for $i<n$. The second-coordinate residual gives exactly the stated lower bound $p^2/2+b^2(q-p)^2/2$. Equality forces $q=p$, then all remaining mass at $n$. The first-coordinate residual vanishes there. On an arbitrary history the resulting residual is $p(x-(r+2)g)$. Dividing the bound by $p^2/2$ gives the coefficient $2(1-p)/p^2=4D$. For a nonzero start apply the bound to its dilation to norm one, then scale back. For a zero start stationarity suffices. This yields (P') with the actual initial squared norm, including for data whose translated start is outside the unit ball.

The right side of (P') is that of (P) minus $2(r+2)U_n$. For independent gradients the linear map $d\mapsto(\langle d,g_i\rangle)_{i=0}^n$ is onto. Translation by a solution taking values $-U_i$ keeps all finite-pair interpolation inequalities and all $u_i$ unchanged and sets each $U_i$ to zero. [Taylor, Hendrickx and Glineur, Theorem 4 and Corollary 1, p. 10](https://arxiv.org/pdf/1502.05666v6#page=10) apply at $\mu=0,L=1$. The change in the squared distance difference is $2\langle d,x_0-x\rangle=-2\sum h_iU_i$, proving (Z).

For dependent gradients the polynomial evaluation matrix is nonsingular because the $n+1$ polynomials have successive degrees with nonzero leading terms and the eigenvalues are distinct. The direct sum preserves the unit Lipschitz bound by adding squared block estimates. Apply (Z) before taking the limit. Only the original block data and the vanishing perturbation occur in that inequality, so no bound on the translating vectors is needed. This completes both directions.

## Additional observation during review

Two scalar witnesses extend the **fixed-output** claims to every dimension $d\ge1$. They also give the exact endpoint gap above the cutoff. This extension is separate from the independent verdict on the original draft.

Use $\phi_\delta(0)=0$, $\phi_\delta'(z)=\min(z,\delta)$, started at one. For $\delta\le1/D$ each query through $n$ has gradient $\delta$, so any fixed affine output equals $1-s\delta$. If $s\le T$, choose $\delta=p^2$. Then $\phi_\delta(1-s\delta)=p^2/2+p^4(T-s)$. If $s\ge T$, choose $\delta=1/D$. Then $1-s/D\le-p$ and $\phi_\delta(1-s/D)=(1-s/D)^2/2$. These bounds are strict off $s=T$. The choice depends on the fixed weights, which is allowed in a worst-case lower bound. The plane retains the stronger property of working for every affine output on one instance.

Under (P), $f(x)\ge\Vert g\Vert ^2/2$ and $\Vert x\Vert \ge\Vert g\Vert$ give $D\Vert g\Vert \le1$. For $t\ge\beta$, smoothness at $x-\beta g$ and $\Vert \nabla f(x-\beta g)\Vert \le\sqrt{2f(x-\beta g)}\le p$ imply

$$
2f(x-tg)\le\big(p+(t-\beta)/D\big)^2=(t-1)^2/D^2.
$$

The second scalar example attains equality. See [Tsai, Fatkhullin, Zhang and He, arXiv v1, Lemma 3.1, (10), pp. 15–16](https://arxiv.org/pdf/2607.02053v1#page=15) for this endpoint lower bound at $m=n$ in their notation and $t>1$. Their asymmetric Huber example can be extended quadratically to the left of the endpoint without affecting the run. See also [Anonymous, Lemmas 1–2, p. 8 and Proposition 3, pp. 9–10](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=8) for the scalar constructions and the square-root continuation argument in the one-step case.

The scalar histories can also force the common vector after the unrestricted minimax exchange. At $\delta=1/D$ we have $z=-p$, $y_n=u_n=0$ and every earlier $y_i,u_i>0$. Thus $Q\le p^2/2$ leaves mass only at $n$ and the minimizer. At $\delta=p^2$ one has $y_n=(1+p)/2$, $u_n=p^2y_n$ and $z-p^2=(1-p)y_n$. Substitution gives $Q=p^2/2+(q-p)^2 y_n^2/2$. This again forces $q=p$. The common vector still requires the unrestricted exchange.

## Exposition

The distinction between the effective step $\beta$ and the prescribed step $t$ is useful. State explicitly that affine coefficients are real and sum to one and that convex coefficients are additionally nonnegative. In the result, qualify endpoint optimality by the output class. In §4 describe assertion 3 as equality of the **worst** endpoint gap with the benchmark. Attainment by a single Huber trajectory is automatic and would not imply (P). The factorization $D=(\beta-1)(2\beta-1)$ explains several otherwise abrupt identities. The unit-step example gives a clear reason to study the affine result.
