# Independent manuscript review of the logarithmic dimension bound

Agent-assisted review, 22 December 2026. I read `paper.tex` at `a7e3b580` and all four included TeX files. I compared the array definition with [Alexandersson’s question of 24 October 2026](https://github.com/PerAlexandersson/RealRooted/issues/2005) and the [catalog statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays).

**Assessment.** I found no substantive gap in the large-dimension result. I checked the orientation reduction, the positive support, the two row-profile tail bounds, the variance correction, the scalar saddle at saturation and in the interior, and the uniform lattice argument. In the logarithmic extension, failure of a sign supplies the lower density bound. At high variance the window error is polynomially small, while the Poisson lower bound decays more slowly than every inverse power along the selected sequence. This suffices for the contradiction and gives no numerical cutoff by itself.

**Changes requested.** Cite Theorem 1 of [the fixed-column paper](../fixed-rank-eventual.tex) where the final deduction uses it. Date the deduction about hypothetical infinite families. The later [uniform eventual theorem](../eventual-all/README.md) rules them out, and the [explicit theorem](../effective-sublinear/README.md) supplies admissible constants. The final sentence of `logarithmic-window.tex` leaves the status of those constants unclear. Make the original all-parameter question explicit, pin the orientation reference, and explain that the two density ranges overlap so the enumeration error is uniform.

**Limits.** I checked [Kahn–Neiman, Lemma 8](https://arxiv.org/pdf/1001.0610v1#page=9), [Canfield–Greenhill–McKay, Theorem 1](https://web.maths.unsw.edu.au/~csg/papers/CGM.pdf#page=2), and [Liebenau–Wormald, Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/2006.15797v1#page=3) against the substitutions. I used the preprint for the last theorem and did not verify the journal equation numbers. I did not reprove the cited theorems, review the separate nested manuscripts or the numerical instance, inspect earlier reviews, or perform a formal or PDF audit.

## Editorial follow-up, 22 December 2026

The revision links the fixed-column input at the deduction and explains the overlap of density ranges. The paper now separates its original non-effective bound from the later uniform and explicit theorems.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1002/rsa.20395
- https://doi.org/10.1002/rsa.21105
