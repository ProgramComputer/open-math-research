# Blind review of the two-curvature ADMM primal residual bound

**Verdict — pass.** The proposed argument proves the full second inequality following Example 3 in Section 3 of [Zamani, Abbaszadehpeivasti and de Klerk, *Mathematical Programming* 208 (2024), p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19), [DOI 10.1007/s10107-023-02037-0](https://doi.org/10.1007/s10107-023-02037-0). The scalar construction attains equality for every parameter choice in the stated range. I found no substantive mathematical gap.

This was an independent, agent-assisted blind review. I read the supplied version-of-record text, the anonymized argument and the twelve Lean files without information about the argument's authorship or prior verdicts. I reviewed the formal statements and proof dependencies at source level. I did not run Lean, audit compiled axioms or replay a kernel export in this review.

## Scope of the claim

The paper's problem (1), Lagrangian (2), Definition 1, optimality conditions (9)–(10), Theorem 3 and the second display row after Example 3 give the following target for ordinary two-block ADMM. With $c_1,c_2\gt 0$, $0\lt t\le c_1$ and $N\ge4$,

$$
\Vert Ax^N+Bz^N-b\Vert \le \frac{\sqrt{\Vert \lambda^0-\lambda^\star\Vert^2+t^2\Vert B(z^0-z^\star)\Vert^2}} {Nt+c_1c_2/(c_1+c_2)}.
$$

The conjecture refers to Theorem 3's assumptions and adds the second relative curvature. If one allows $c_2=0$, that boundary is already Theorem 4, equation (22). The present result concerns the positive second curvature. The neighboring dual objective conjecture is separate.

The argument uses the paper's order of the updates, with the old second block in the first minimization, the new first block in the second, and the positive residual increment in the multiplier. Its Lagrangian minimum follows from feasibility, primal and dual attainment and equality of their values. Taking the effective domains of the paper's proper objectives gives exactly the domain formulation used here. The shifted squared seminorm definition is equivalent to the segment inequality by expanding the squared norm of a convex combination. The proof allows rank-deficient maps, arbitrary initial multiplier and second block, and every choice of attained minimizers. In particular it never needs $g(z^0)$ to be finite.

## Mathematical checks

I use the proposed argument's notation, with $n=N$. I independently expanded the main identities using exact integer polynomial coefficients after clearing denominators. Each quadratic identity in vectors can be checked on one coordinate with independent scalar symbols, since the finitely many vectors span a finite-dimensional inner product space and each quadratic part sums over an orthonormal basis. The objective-value terms cancel separately.

1. **Support.** The dual update gives $u_{i-1}=u_i+x_i+z_i$. Thus the supporting slopes after centering and dividing by $t$ are $u_{i-1}-x_i-z_{i-1}=u_i+d_i$ and $u_{i-1}-x_i-z_i=u_i$. A convex combination of weight $\theta$ with a comparison point gives a first-block remainder $\theta(a+1)\Vert x_j-x_i\Vert^2$ after division by $t\theta/2$. The second block gives the analogous $b+1$ remainder. They vanish as $\theta$ decreases to zero. At the saddle point one fixes the other block and omits the penalty. This proves the two parts of $B_i$ separately and all required support inequalities, including comparisons with the reference point.

2. **Potential and variation.** Substitution of $u_k=u_{k+1}+x_{k+1}+z_{k+1}$ gives the stated one-step identity with all four interpolation weights, the stated remainder square and $w_k=2k^2-3k-1$. I checked the initialization separately. The exceptional $w_1=-2$ combines with the initial and first-step squares to leave $2\Vert x_2-Y\Vert^2$. All discarded terms have nonnegative coefficients, including when $a=1$. The squared-mean bounds apply because $a-1\ge0$ and $b\gt 0$. For $Y=X$ the deviation $P=\sum_{i=2}^{n-1}(x_i-X)$ equals $x_2-X-\sum_{k=3}^{n-1}(k-2)v_k$. There are $n-2$ terms. Since $w_2=1$ and $w_k-2(k-2)^2=5k-9\ge0$ for $k\ge3$, the claimed $2\Vert P\Vert^2\le(n-2)M$ follows.

3. **Endpoint cancellation.** Subtracting $L^f_{1n}+n(L^f_{n*}+L^g_{n*})$ from the lower bound removes the objective values. My expansion gives the displayed bound on $\Delta$, including $\Vert z+U\Vert^2$ and $-2n d\cdot X$. Adding the two directions of the first-block supports gives $a\Vert U\Vert^2\le U\cdot(p_1-p_n)$ with $p_1-p_n=T-X-U-z-d$. For the second block, $u_n-u_{n-1}=-R$ yields $d\cdot R\le-b\Vert d\Vert^2$. Both proposed corrections therefore weaken the lower bound in the valid direction.

4. **Curvature and energy.** The harmonic splitting leaves $\Vert D+L\Vert^2+(a+b-1)\Vert L\Vert^2$, nonnegative by $a\ge1$. Its two applications use the weights $1/n$ and $n$. The identities $nh=s(1+h)$ and $q(1+h)=ah$ hold, so the terms in $U\cdot T$ and $d\cdot R$ cancel. The energy completion uses $1+(a+2)h+(a+1)h^2=(1+q)(1+h)^2$. Multiplication by $1+q$ gives precisely the claimed two squares. On collecting the three differences, the negative square in $S$ has argument $E-nX+(1+h)U=P+(2+h)U$. I obtain the same coefficient $a+1+ah-(a+1)h^2$ on $\Vert U\Vert^2$.

5. **Final signs and scaling.** After absorbing $2hU\cdot d$, the coefficient of $\Vert d\Vert^2$ becomes $n(n-3)$ and the coefficient of $\Vert U\Vert^2$ is at least $2+h-3h^2\ge2$. The estimate $0\lt h\le1/3$ makes $(2+h)^2\le49/9\lt 6\le n+2$. Weighted Cauchy and the variation estimate therefore bound the entire negative square in magnitude, including at $n=4$. Moving $K\Delta$ to the other side yields $(n+C)^2\Vert R\Vert^2\le\Delta$. Multiplication by $t^2$ and $tC=c_1c_2/(c_1+c_2)$ give the conjectured bound, also when the initial energy vanishes.

## Sharpness

Both hinge objectives are closed and finite, and subtracting the respective quadratics leaves convex functions. Their minima at zero give a feasible saddle point at multiplier zero. Both kink intervals start at $C_0r$, since $c_1X_0=c_2Z_0=C_0r$, and $X_0+Z_0=r$. At step $i$ the required second-block slope is $C_0r+(n-i)tr$. The first-block slope is the same except for the extra $tZ_0$ at $i=1$. Since $0\lt Z_0\lt r$, both slopes lie in $[C_0r,C_0r+2ntr]$ for every step. Convex optimality certifies the iterates, the multiplier increases by $tr$ each time, and the initial numerator is $(nt+C_0)r$. The final residual is $r$ as claimed.

## Formal coverage

The declaration `Admm.resolution : Admm.Claim` in `AdmmResolution.lean` reaches the entire conjectured inequality as specified in `AdmmQuestion.lean`. The latter gives both domain-relative convexity hypotheses, the feasible Lagrangian minimum, both minimizing inequalities for each $k\lt N$, the multiplier update, and the exact unsquared norm bound. Dropping closedness, nonzero-map and finite-dimensional restrictions generalizes the setting. The saddle point witnesses nonempty domains. No initial point membership is imposed.

`AdmmSupport` and `AdmmBridge` derive the data of `AdmmData` from those assumptions and restore the original units. `AdmmPotential`, `AdmmVariance` and `AdmmChain` prove the weighted estimate by induction. `AdmmResolution` supplies the terminal energy and monotonicity steps. `AdmmTail`, `AdmmScale`, `AdmmClose` and `AdmmFinish` recover the full squared denominator. Thus the normalized interpolation inequalities are proved internally. I found no extra mathematical premise or omitted bridge to the ADMM iterates. The equality construction is a separate paper proof outside this Lean theorem.
