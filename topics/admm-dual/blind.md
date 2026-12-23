# Blind review of the ADMM dual objective bound

Agent-assisted blind review, 23 December 2026. I read the anonymous manuscript and checked the mathematics before opening the 15 Lean sources. I had no role in developing or previously reviewing this argument. The manuscript reviewed had SHA-256 digest `9c066f8eda912869e8f84b2ad0fdf9e55c4974807d6f0fc135a35643271b5068`.

**Verdict.** The proof settles the first conjectured inequality after Example 3 in Section 3 of [Zamani, Abbaszadehpeivasti and de Klerk, Mathematical Programming 208 (2024), 243–276](https://doi.org/10.1007/s10107-023-02037-0), [printed p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19), for positive relative moduli. I found no mathematical gap. The scalar example also proves sharpness for every admissible choice of the four parameters. This additional conclusion is proved on paper only.

## Comparison with the source

I checked the problem, Algorithm 1 and the Lagrangian on p. 244, strong duality on p. 245, the seminorm and Definition 1 on p. 246, Theorem 3 on p. 255 and the displayed conjecture on p. 261. The order of the block minimizations, the sign and scale of the multiplier update, the arbitrary initialization, the range $0\lt t\le c_1$ and the horizon $N\ge4$ agree. The manuscript uses the same numerator and denominator $4Nt+2c_1c_2/(c_1+c_2)$. The feasible optimum and zero duality gap at the optimal multiplier imply the saddle inequality by evaluating the Lagrangian at that pair. The domain formulation admits the closed proper objectives of the source, including rank-deficient constraint maps.

The source writes the dual value as a minimum on p. 244 and gives its conjugate representation in equation (7) on p. 247. The manuscript uses the infimum, which equals that conjugate value and agrees with the minimum whenever attained. The proof establishes finiteness without requiring a final Lagrangian minimizer. It makes no separate assertion of existence of the auxiliary minimizer discussed next to equation (12) on p. 249. This distinction does not weaken the claimed inequality.

## Independent mathematical checks

- The segment test at each exact block minimizer gives the supports with slopes $u_i+d_i$ and $u_i$. At the saddle, fixing the other block gives each separate lower bound. There is no need to evaluate $g$ at the initial point.
- I checked the one-step identity, initialization, boundary reduction, mean remainder and final two square completions by exact polynomial expansion in scalar variables. This suffices for the quadratic vector identities by bilinearity and symmetry. The negative weight $w_1$ is absorbed by the two initial squares. In the deviation bound, $P$ is a sum of $n-2$ terms and $w_k-2(k-2)^2=5k-9$ for $k\ge3$.
- At the terminal multiplier the first support leaves a term bounded by $\Vert d\Vert^2/(2a)\le\Vert d\Vert^2/2$ for every competitor. The second support incurs no loss. Subtracting $L^f_{1n}$ from the lower bound cancels $F_1$. Adding the nonpositive correction from the two endpoint supports is legitimate even though one of those supports already entered the previous bound.
- In the mean estimate the identity $nh=s(1+h)$ cancels the mixed term in $T$. After absorbing $2hU\cdot d$, the remaining coefficient on $\Vert d\Vert^2$ is $n(n-4)$, including the zero endpoint at $n=4$. The coefficient on $\Vert U\Vert^2$ is at least $2+h-3h^2\ge2$. The weighted Cauchy bound therefore closes. With $w=u-nR$, the two completions give $4nL\le(1-C/(2n+C))\Delta$. Rescaling gives the exact stated constant.
- In the example the two slopes at the kinks range from $C_0r$ to $(C_0+2nt)r$. The first step requires the extra $tZ_0\le tr$, which fits because $-\lambda_1=(C_0+(2n-1)t)r$. All later steps use $-\lambda_i$ in both intervals. The zero saddle gives the optimum, and evaluation at the final kink pair yields error $(nt+C_0/2)r^2$ with numerator $(2nt+C_0)^2r^2$.

## Exposition

The paper is self-contained for a researcher familiar with convex optimization. The explanation of the first block's lag and the cost of evaluating the dual objective makes the later reservation of $2n\Vert d\Vert^2$ understandable. The most compressed transition is the mean estimate. I recommend one sentence explaining that $h$ is chosen to cancel the term in $U\cdot T$ and $\beta$ is chosen to complete the next square. I also recommend explicitly connecting the infimum convention with equation (7) of the source. These are clarifications. Neither calls for a change to the proof.

## Lean coverage

I inspected the source of all 15 submitted modules. `Admm.Relative` expresses the segment inequality equivalent to Definition 1 by expanding the squared seminorm. `Admm.DualInfimumClaim` includes the exact two minimizations at each step, the multiplier update, feasibility, the saddle inequality and both relative convexity assumptions. It leaves the starting second block unrestricted and quantifies over real inner product spaces. Specializing to Euclidean spaces covers the original setting.

`Admm.dual_bridge` derives the normalized data from those hypotheses, including arbitrary terminal competitors. `Admm.dual_estimate` uses the weighted chain and the terminal estimates. The resulting `Admm.dual_comparison` is converted to `Admm.dual_resolution : Admm.DualInfimumClaim` through `Admm.dualGap_iff` and `Admm.toInfimum`. The feasible pair ensures nonemptiness, the saddle value is a least element at the reference multiplier, and the theorem explicitly proves boundedness below at the final multiplier. Thus the formal statement covers the whole conjectured upper bound, including finiteness. It omits the separate sharpness example as disclosed.

This was a mathematical and source-level review. I did not compile the files, inspect a kernel export or run an axiom audit. I did not assess priority or the references withheld for anonymity.
