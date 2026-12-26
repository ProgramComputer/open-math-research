# The gradient-norm converse · 26 December 2026 UTC

## The claim

[Anonymous, *When averaging beats the last gradient iterate*, 20 December 2026, v0.1.0-candidate](https://doi.org/10.5281/zenodo.25459872), [§15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19), asks the question for two metrics. See the [definitions](https://github.com/ipitchford/gradient-descent-averaging-two-steps/blob/7a0358bd0ebe96dba275ae01a15a7eef78709f4a/paper/averaging.tex#L216-L252) and [statement](https://github.com/ipitchford/gradient-descent-averaging-two-steps/blob/7a0358bd0ebe96dba275ae01a15a7eef78709f4a/paper/averaging.tex#L1175-L1196) in the released source. The [earlier check](../literature.md) compared the PDF and the release. This investigation concerns the norm row of §2, Table 2, p. 4.

Take a positive length $N$, positive $L,R$ and prescribed positive steps $h_i$ of sum $s$. Run $x_{i+1}=x_i-(h_i/L)\nabla f(x_i)$ on differentiable convex functions with $L$-Lipschitz gradient, starting within $R$ of a minimizer. One convex weight vector $\sigma$ on the $N+1$ iterates is fixed before taking the supremum over functions, minimizers, starts and all positive finite dimensions. Write $W_\infty(\sigma)$ for that supremum of $\Vert\nabla f(\sum_i\sigma_i x_i)\Vert^2/(L^2R^2)$. Does

$$
W_\infty(e_N)>(1+s)^{-2}
\quad\Longleftrightarrow\quad
\inf_{\sigma\in\Delta_N}W_\infty(\sigma)<W_\infty(e_N)
$$

hold for every schedule? The unresolved direction at selection was from left to right.

## Distinctions that matter

- [Luner and Grimmer](https://doi.org/10.1287/moor.2024.0449) discuss the converse in [arXiv v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12). Their displayed Conjecture 3.3 asks for a score below the benchmark itself. [Fithian, Niazadeh and Nuti, 3 June 2026, p. 37, Corollary 1 and Remark 1](https://pranavnuti.com/Solving_Open_Problems_in_Operations_Research_using_AI.pdf#page=37) disprove that stronger condition and distinguish the comparisons.
- The [unrefereed release](https://evidencepress.org/releases/gradient-descent-averaging-two-steps/) reports positive answers through two steps and an obstruction in dimension one with four steps. Those are external proofs reported, independent check pending. Neither is used here. A fixed-dimension example cannot rule out a larger worst case in another dimension.
- The [objective-gap result](../README.md) does not imply the norm result. The gradient norm need not be convex on the segment. The new argument constructs a different function after the weights are fixed, while preserving all update equations.

## Selection and renewal

[Issue #776](https://github.com/ProgramComputer/open-math-research/issues/776) records the initial screen, impact and decision rule. The screen included GitHub code, issue and repository searches, web searches by title, author and equivalent formulation, and Chrome searches of X Latest for `"gradient norm" ("Luner" OR "Grimmer" OR "dimension-free averaging")`, `"averaging beats the last gradient iterate"` and `"Luner" ("Grimmer" OR "averaging" OR "Conjecture 3.3")`. The exact title phrase returned no results there. Related work concerned rates and duality.

On renewal I checked the source repository head again. GitHub CLI searches included repositories matching `"averaging beats the last gradient iterate" in:readme`, issues matching `"Luner" "Grimmer" "gradient norm" "averaging"` and code matching `"Conjecture 3.3" "averaging" "Grimmer"` or `"978/719" "14/9" "gradient"`. The relevant hits were the December release and this investigation. Web searches combined the title with “gradient norm”, “counterexample”, “fixed output” and “three steps”, the two authors with “Conjecture 3.3”, “stationarity” and “dimension”, and “gradient descent”, “Huber”, “gradient norm”, “averaging”, “strictly optimal last” and “positive schedule”.

I searched X Latest directly in Chrome for `("Luner" OR "Grimmer" OR "Conjecture 3.3") ("averaging" OR "last iterate") ("norm" OR "gradient")`. The [author post](https://x.com/prof_grimmer/status/1759686001247605154) and [arXiv announcement](https://x.com/mathOCb/status/1760183660534530151) led back to the original work. I found no competing resolution of the unrestricted norm claim in the material inspected. Search indexes and visible posts are incomplete. This does not establish priority.
