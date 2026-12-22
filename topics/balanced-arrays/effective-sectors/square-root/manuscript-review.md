# Independent manuscript review of the effective square-root bound

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/effective-sectors/square-root/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/effective-sectors/square-root/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** The proof supports the wider corank range advertised in the README. The final theorem uses $50n(d-r)\le29d^2$ together with $d^2\ge16384n\log(n+1)$. The first theorem proves a narrower sufficient condition. The conclusion is simple negative zeros throughout the stated range of [Alexandersson’s array model](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays).

## Proof checks

The cyclic construction verifies the degree. The [orientation bound](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) handles $d\ge n$ directly. For $d\lt n$ the dimension hypothesis gives $d\gt 16384\log(n+1)$. The [unrestricted mesh estimate](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/full-rank-root-stability.md) uses same-sign factors of equal degree, as required by [Katkova, Shapiro and Vishnyakova, Theorem 6](https://doi.org/10.1016/j.crma.2010.11.031). Half that mesh suffices at the geometric midpoints. Charging each close factor to its variance contribution gives the factor $8\log(n+1)$ in the contour estimate.

I checked the block shift on both sides of a mode. The shifted sets stay disjoint. Summing the tails gives $74L^2/9$ as an upper bound on the second moment about the mode. The resulting $m\lt 6N/5$ yields $V\le72N/d$. In the two shorter bands of the refinement, summing one-step tails gives $20/9$ and $35/9$. For the first band the row tail exponent per unit $M$ is at least $(0.99-116/125)^2/(2\cdot0.99)\gt 1/520$. The analogous bounds in the other bands exceed $1/100$ and $1/28$. All three dominate the contour loss after including the union bound.

At the new join, $k_0=n-\lfloor5d/8\rfloor$, the estimate also covers $k_0-1$ when bounding the second outward ratio. The tail fraction is at most $0.906/(1-0.453\cdot0.205)\lt 1$. The disk counts order the comparison radii across the join and the opposite signs give one simple root per interval. I replayed the pinned [constant checks](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/effective-sectors/square-root/verify-constants.py). The rational comparisons passed and the example degree was 999,999,750,000,000,000.

## Exposition and limits

State that the row law is binomial conditional on each fixed value of $H$ in the good event, then average the uniform bound. Identify the wider theorem by number in the introduction and label the degree example with its chosen corank of 250,000. The [later eventual theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/eventual-all/README.md) leaves its threshold unspecified. The present result gives an explicit sufficient condition. The arithmetic replay supplements the written proof and gives no Lean or Rocq coverage.

## Editorial follow-up, 22 December 2026

Identified Theorem 4 as the wider result and stated the chosen corank of 250,000 for the degree check. Conditioned on each fixed omission count before averaging the uniform row bound in both arguments. Compared the explicit criterion with the unspecified eventual threshold.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1080/01621459.1963.10500830
