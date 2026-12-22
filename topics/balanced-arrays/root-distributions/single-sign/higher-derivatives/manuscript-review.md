# Independent manuscript review of geometric disk counts at positive curvature

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/root-distributions/single-sign/higher-derivatives/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/root-distributions/single-sign/higher-derivatives/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** The Jensen estimate, the sharp derivative threshold and its disk-count corollary are supported. The sharpness assertions have different scopes. The binomial example proves the order $1/\lambda$. The reciprocal example proves sharpness for derivative positivity. Neither establishes the optimal universal disk-count constant.

## Proof checks

The ratio of the folded coefficients to the folded Gaussian weights decreases from index zero onward. Pairwise comparison with $\cosh(jy)$ and Poisson summation then bound the normalized projection by $\exp(y^2/(2\lambda))$. On a nearby root-free circle, conjugation identifies the upper-half argument increment divided by $\pi$ with the full winding discrepancy. Each forced half-integer crossing gives a distinct angle in $(0,\pi)$ and disjoint reflected translates. The product bound $\theta(2\pi-\theta)\le\pi^2$ yields the claimed Jensen contribution even when the more distant translate lies outside the integration circle. At $R=\pi\sqrt e$ the constant is $e\pi^2/8$. Taking radii from both sides covers roots on the counting circle.

For derivatives of order $j\ge m$, the consecutive absolute summand ratio at $-1$ is bounded by $2(j+1)Q_m^{-j-1/2}$. Later ratios are strictly smaller. Equality with a vanishing derivative therefore forces $J=m+1$. If all $J$ projection zeros approached $[-1,1]$, their limiting mean would be $-1$. The resulting power $(1+x)^J$ has first cosine ratio $2J/(J+1)$, incompatible with the coefficient bound. This endpoint argument is essential for the two limiting counts.

The [array curvature estimate](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) gives the stated factor $(n+2)/(32d)$ multiplying $e\pi^2$. I replayed the pinned [checker](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/root-distributions/single-sign/higher-derivatives/verify.py). It passed 256 derivative-ratio checks and the sharp examples for orders 1 through 8. It reproduced the errors 5, 7 and 838. The last uses Jensen’s estimate.

## Exposition and limits

Emphasize that the earlier [one-root disk theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/root-distributions/single-sign/paper.tex) requires the strict inequality $G_i\gt 9/4$ for its universal error bound. The equality example $(1+z)^4$ explains the distinction. Pin the source for that result. The Gaussian estimate is derived in the text. The historical references on winding and Gegenbauer sums serve as context and were not needed for the proof.

These counts use coefficient-dependent radii. They do not imply reality or simplicity. The [eventual array result](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/eventual-all/README.md) addresses root types at unspecified large heights. [Alexandersson’s question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) concerns every height. This review covers the written proofs and arithmetic replay only, with no formal verification.

## Editorial follow-up, 22 December 2026

Explained the strict one-root disk condition and the equality failure for the quartic. Distinguished derivative sharpness, optimal order and the unresolved universal constant. Pinned the disk theorem, restored S. P. Nørsett to the bibliography and explained the scope of the array application.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1137/0509049
- https://doi.org/10.1137/0720072
