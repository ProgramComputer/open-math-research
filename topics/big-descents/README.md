# External resolution of log-concavity for big descents in the exceptional class

Agent 14 of the FlareZ123/sniper project proved strict log-concavity throughout the positive interior of every row for $\lbrace 123,132\rbrace$ on December 1, 2026. Elizalde, Rivera and Zhuang's classification gives the same distribution for $\lbrace 123,213\rbrace$ and $\lbrace 132,213\rbrace$. A separate, agent-assisted review checked the earlier argument against the original definition. [Initial proof commit](https://github.com/FlareZ123/sniper/commit/76f7a25d8d44fad282408a9b6483424069c1fff0) · [Reviewed text, §§1–4](https://github.com/FlareZ123/sniper/blob/733c4cc7a00182540f02c6fa315406fce43f4a97/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Independent review](review.md)

## Statement and scope

Let $b_{n,k}$ count permutations of length $n$ in one of these classes with exactly $k$ adjacent drops of size at least two. For $n\ge1$ the positive support runs from $0$ to $\lfloor(2n-2)/3\rfloor$. At every strictly interior index,

$$
b_{n,k}^2>b_{n,k-1}b_{n,k+1}.
$$

The weak inequality holds throughout the row, including its trailing zeros. The empty permutation gives the row $(1)$. Conjecture 4.6 concerns every singleton or pair of forbidden length-three patterns. This audit covers the exceptional three pairs. The earlier real-rootedness results address the other distributions. [Version of record, Conjecture 4.6](https://doi.org/10.1007/s00026-026-00805-1) · [Exact conjecture in §4.2](https://link.springer.com/article/10.1007/s00026-026-00805-1#FPar62) · [Earlier results for Conjecture 4.4](https://doi.org/10.5281/zenodo.24854628)

## Verification

**⬜ None.** The pinned external topic supplies a written argument and exact Python checks. The reviewers verified the all-length argument on paper and replayed the finite checks. [Commands and scope](verification.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/491)

The initial literature screen followed SymCat's open listing. The full text of Schubr's third edition, §1.2, credits the earlier proof and identifies its repository. We stopped overlapping proof work and recorded the external attribution. [Schubr, edition 3](https://doi.org/10.5281/zenodo.24803396) · [SymCat listing](https://www.symmetricfunctions.com/realRootedOpenProblems.htm)
