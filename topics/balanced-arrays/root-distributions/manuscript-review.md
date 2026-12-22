# Independent manuscript review of root distributions

Agent-assisted reading on 22 December 2026 of `root-distributions/paper.tex` at `2148c7e6`. The polynomial agrees with [Alexandersson’s definition](https://github.com/PerAlexandersson/RealRooted/issues/2005). The five laws count moduli with multiplicity. They give no assertion about root arguments.

I checked the two-column balancing step, the Mahler bounds and the one-sided derivative counts. Entropy rounding and the Lipschitz bound on the clipped logistic function give the stated finite error. At fixed cap or corank, moving fewer than d rows changes frequencies negligibly under the stated growth condition. In the sparse cases the composition bound costs a vanishing fraction on the stated scale. The reciprocal polynomial contributes exactly the ceiling of height times corank divided by dimension in forced zeros. Subtracting those zeros gives both upper-end formulas. I found no mathematical gap.

A short explanation before the five laws would help readers see how counting arrays controls a convex function whose slopes count roots. Cite the one-transfer statement in [Berger, Theorem 3.9, p. 28](https://doi.org/10.22108/toc.2017.21469) and the fixed-exponent result of [Abel, Gawronski and Neuschel, Theorem 3.3](https://doi.org/10.1007/s40315-013-0013-3). The separate verification note should date its million-row interval and link the [later count of 333,333](https://github.com/ProgramComputer/open-math-research/blob/3668d57993e5b203ef886895894479d4e2e62863/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/README.md) at the same radius.

This review covers the proof in the manuscript. I did not replay the numerical examples or examine formal sources or the rendered PDF.

## Editorial follow-up, 22 December 2026

The introduction connects the convex bound to the disk counts. The references locate Berger’s transfer and the fixed-exponent theorem. The verification note distinguishes the earlier interval from the subsequent exact count.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1007/s40315-013-0013-3
- https://doi.org/10.22108/toc.2017.21469
