# Independent blind review of the ADMM primal residual bound

**Verdict.** Pass for the entire open primal residual inequality with $c_2\gt 0$. I found no mathematical gap or extra restriction on the iterates. The Lean sources prove the estimate from the two block minima, the multiplier update, a feasible saddle point and relative convexity. The dual objective inequality in the same display, a dual residual bound and sharpness by attainment are outside this verdict.

This was an agent-assisted blind review on 22 December 2026. I received the publisher text and HTML and twelve anonymized Lean source files, without the proposed proof's authorship or earlier verdicts. I checked the mathematical argument and the coverage of the source theorem. I did not run Lean, inspect an exported environment or replay it with a second kernel. The build, actual axiom list, export comparison and replay require separate verification.

## Source and scope

I checked Zamani, Abbaszadehpeivasti and de Klerk, [The exact worst-case convergence rate of the alternating direction method of multipliers](https://doi.org/10.1007/s10107-023-02037-0), *Mathematical Programming* 208, Section 3, second conjectured inequality after Example 3, p. 261. Theorem 3 supplies $c_1\gt 0$, $t\le c_1$ and $N\ge4$. The penalty $t$ is fixed and positive. With $g$ also strongly convex relative to $B$, the claimed bound is

$$
\Vert Ax^N+Bz^N-b\Vert \le \frac{\sqrt{\Vert \lambda^0-\lambda^\star\Vert^2+t^2\Vert B(z^0-z^\star)\Vert^2}} {Nt+c_1c_2/(c_1+c_2)}.
$$

The paragraph leaves the sign of $c_2$ implicit. The paper recognizes zero as the convex case after (5). At $c_2=0$ the displayed bound is exactly Theorem 4, equation (22). The submitted Lean statement requires $c_2\gt 0$, which covers the whole additional case. A claim of Lean coverage including the zero endpoint would exceed this theorem.

In §1 the authors assume primal attainment, a corresponding multiplier, strong duality and attained block minima. Thus the feasible optimum minimizes the ordinary Lagrangian at that multiplier. This is precisely the comparison used in the Lean statement. The supplied HTML refers to Algorithm 1 as a separate image. I checked its block order, signs and coefficients against the explicit optimality conditions (9), multiplier update preceding (10) and indexed equations (13). The first block uses $z^{k-1}$, the second uses $x^k$, both use $\lambda^{k-1}$, and the multiplier adds $t$ times the new residual. Terms constant in a block do not affect its minimizers.

## Formal statement

In `AdmmResolution.lean`, the theorem `Admm.resolution` proves `Admm.Claim` as specified in `AdmmQuestion.lean`. The claim permits arbitrary real inner product spaces, including the Euclidean spaces in the paper. Matrices act as linear maps. It requires neither full rank nor injectivity. The real functions restricted to their effective domains represent the finite values of the extended objectives. Membership holds for the optimum and all updated blocks. No finite value or supporting inequality is required at $z^0$. There is no special initialization of $\lambda^0$, no uniqueness hypothesis and no normalization of the initial energy.

`Admm.Relative` is Definition 1 in segment form. Indeed, subtracting $c\Vert A\cdot\Vert^2/2$ from the function before Jensen's inequality gives exactly the correction $cs(1-s)\Vert A(u-v)\Vert^2/2$. Domain membership on the open segment handles infinite values, and the two endpoints are identities. Omitting closedness broadens the theorem because the minima needed in the proof are given. The generalized formulation therefore covers the paper's problem directly.

## Reconstruction and checks

1. **Block inequalities.** In `AdmmSupport.lean`, test a minimizing block $x$ against $x+s(y-x)$ and expand the penalty. After dividing by $s\gt 0$, the error in the desired support inequality is at most $s(c+t)\Vert A(y-x)\Vert^2/2$ for every $0\lt s\lt 1$. This proves the support inequality with full modulus $c$. Setting the penalty to zero gives the corresponding saddle inequalities. The bridge centers the images $p_i=A(x^i-x^\star)$, $q_i=B(z^i-z^\star)$, sets $u_i=(\lambda^\star-\lambda^i)/t$ and divides the Lagrangian-adjusted objective differences by $t$. Write $a=c_1/t\ge1$, $\beta=c_2/t\gt 0$. I get $u_{i-1}=u_i+p_i+q_i$ and support slopes $u_i+q_i-q_{i-1}$ and $u_i$, respectively. These are the signs in `Admm.Data`. Every field is derived.

2. **Accumulation.** In `identity_step` the two directed first-block comparisons carry weights $k^2-1,k^2-k$ and the second-block comparisons carry $k^2+k,k^2$. Expanding with $u_k=u_{k+1}+p_{k+1}+q_{k+1}$ gives the potential difference. All those weights are nonnegative. The separate coefficient $2k^2-3k-1$ is negative at $k=1$. The proof retains it and uses
   $\Vert 2p_2-p_1-Y\Vert^2-2\Vert p_2-p_1\Vert^2=2\Vert p_2-Y\Vert^2-\Vert p_1-Y\Vert^2$.
   This establishes the initial pair. For $k\ge2$ the coefficient is at least $2(k-2)^2$. With $Y=p_N$, $E=\sum_{i=1}^N p_i$, $J=\sum_{i=1}^N q_i$, $X=p_N$, $Z=q_N$, $U=p_1-X$, the resulting variation term $M$ satisfies $2\Vert E-NX-U\Vert^2\le(N-2)M$. I checked the increment of the deviation, $-(k-2)(p_{k+1}-p_k)$, including the zero increment at $k=2$.

3. **Endpoint.** Subtracting the first-to-last block comparison and $N$ times the two upper support slacks from the accumulated bound cancels the objective values. Put $R=X+Z$, $d=q_N-q_{N-1}$ and $T=E+J=u_0-u_N$. Summing both directions of the first-block comparison gives $\langle U,aU+p_1+d+q_0\rangle\le\langle U,T\rangle$. The last two second-block comparisons give $\langle d,R\rangle\le-\beta\Vert d\Vert^2\le0$. Both signs agree with `Admm.finish`.

4. **Curvature correction.** Put $s=\beta/(a+\beta)$, $C=as$ and $h=s/(N-s)$. Then $0\lt h\le1/3$. The tail estimate uses the exact decomposition
   $a\Vert X\Vert^2+\beta\Vert Z\Vert^2=C\Vert R\Vert^2+(a+\beta)\Vert X-sR\Vert^2$
   twice, with shifts $-d$ and $(1+h)U$ for the endpoint and sums respectively. The remaining square is bounded by $\Vert E-NX-U+(2+h)U\Vert^2/N\le M+2\Vert U\Vert^2$ using $N-2+(2+h)^2\le2N$. The closing coefficient has slack $(a-1)(1+h-h^2)+h(1-3h)\ge0$. This checks the limiting permitted values $N=4$ and $a=1$ as well.

5. **Recovery.** The endpoint inequalities eliminate the mixed terms with multipliers $2h$ and $2Ns$. Writing $I=\Vert u_0\Vert^2+\Vert q_0\Vert^2$, the scale estimate recovers $CI/(N+C)$ by completing squares in $u_N-(C/N)T$ and $q_0+(1+C/N)(1+h)U$. The resulting inequality $N(N+C)\Vert R\Vert^2+CI/(N+C)\le I$ gives $(N+C)^2\Vert R\Vert^2\le I$. Multiplying by $t^2$ and using $tC=c_1c_2/(c_1+c_2)$ gives the exact last-iterate bound.

The source chain ends in `Admm.resolution : Claim := bridge estimate`. I found no admitted lemmas, extra axioms or reliance on numerical certificates. The paper-to-formal comparison above is a mathematical review of the definitions. The Lean proof itself includes the entire passage from those definitions to the final bound.
