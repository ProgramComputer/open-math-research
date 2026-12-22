# Independent manuscript review of the rank-dependent dimension bound

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/rank-dependent/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/rank-dependent/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** The proof establishes the two stated ranges with existential constants for every fixed $0\lt \varepsilon\lt 1/5$. I found no mathematical gap. The [uniform eventual theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/eventual-all/README.md) now covers every dimension $d\ge2$ at sufficiently large height. The rank-dependent proof retains a separate explanation of the local signs. Neither theorem gives a numerical cutoff for [Alexandersson’s all-row question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays).

## Proof checks

Negating the uniform claim permits exceptions with both $n$ and $d/\sqrt{nr/\log n}$ tending to infinity. The [logarithmic dimension theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/logarithmic-window.md) bounds $d\log n/n$ on this sequence. The [orientation inequality](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) forces a failed sign to have $k\ge d/\log4-1$. These two inputs yield $r/d=o(1)$, $b=d^2/n=O(r)$ and a uniform lower curvature of order $b/r$.

I checked the two enumeration substitutions against the cited hypotheses.

- [Greenhill, McKay and Wang, Theorem 1.3 and Corollary 5.2](https://web.maths.unsw.edu.au/~csg/papers/irregular-final.pdf#page=33) apply to every allowed small-rank profile. The maximum-degree product divided by $S^{2/3}$ is $O(n^{-5\varepsilon/6}\sqrt{\log n})$. Equal columns give $\nu_2=0$. The bound $\mu_2\le2r$ gives the second moment restriction. The conditional averaging error remains polynomially small after paying the inverse central mass.
- In [Liebenau and Wormald, Theorem 1.1 and Remark 1.2](https://doi.org/10.1002/rsa.21105), equations (3) through (5) give a power saving since $-2\varepsilon+\kappa(5/2+10\varepsilon)\lt 0$ for sufficiently small $\kappa$. Equal columns remove the column variance. Convex domination controls exceptional profiles under the actual array law. The small exponential moments at arguments of order $n^{-1/3}$ suffice for the conditioned scalar law.

The two Fourier arguments supply the needed relative errors at the integral mean. When $V_k$ is small, entropy curvature on the middle half of the window dominates the logarithmic conditioning loss. Otherwise relative variance variation excludes both real endpoints, even a nonintegral upper saturation quota. Summing the local curvature errors costs at most a factor of order $J^3$. Since $r/b=o(\log n)$, the Gaussian lower bound dominates the resulting inverse power of $n$. The sign contradiction then exhausts the degree.

## Exposition and limits

Replace the statement that all remaining parameters are open with a dated comparison to the later theorem. Introduce the row tilt and the purpose of the two enumeration formulas before the contradiction. Pin the logarithmic and orientation references, and remove literal Markdown asterisks around the journal title in Appendix A. I checked the cited enumeration hypotheses and their use. I took the earlier logarithmic theorem as an input and did not audit a formal proof.

## Editorial follow-up, 22 December 2026

Introduced the tilted row law and explained what each prescribed-margin theorem contributes before the contradiction. Pinned the orientation and logarithmic inputs, corrected the bibliography and replaced the outdated claim about remaining parameters with the scope of the uniform eventual theorem.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1002/rsa.20395
- https://doi.org/10.1002/rsa.21105
- https://doi.org/10.1080/01621459.1963.10500830
