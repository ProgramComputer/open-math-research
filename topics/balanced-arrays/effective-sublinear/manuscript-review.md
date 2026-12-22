# Independent manuscript review of the explicit dimension bounds

Agent-assisted review, 22 December 2026. I read `paper.tex` and `angular.tex` at `a7e3b580` against [Alexandersson’s question](https://github.com/PerAlexandersson/RealRooted/issues/2005).

**Assessment.** I found no substantive mathematical gap in the two large-height results. I checked the subset cumulants, the row-angle envelope, the comparison under ordered profile coupling, the finite theta tolerance and the transfer to the smaller dimension threshold. I followed the cancellation of the radial and determinant phases and checked the principal error budget against the three remaining regions. At quadratic aspect the example gives displacement $\pi^3/16$, with negative cosine. This disproves the geometric sign test there. The polynomial still has simple negative roots by the separate quadratic-aspect result.

**Changes requested.**

- In `angular.tex`, the complement-of-balls argument prints escaped TeX commands. Restore $\sum_j x_j^2\le(\pi^2/4)2D/(1+R_0/d)<3D$. This follows from the chord lower bound on principal angles. Define the row law and the odd labels before using them and give the torus normalization.
- In `paper.tex`, state $p_i=\ell_i/d$ and $\sum_i\ell_i=dk$ before using the centered variance identity. Distinguish the column-balance probability from angular power sums. Explain that the [ordered coupling](../adjacent-quotas/comparison.md) uses interval-supported log-concave weights and that the [scalar local limit estimate](../adjacent-quotas/scalar.md) has separate hypotheses from the earlier aspect theorem.
- Include the short Bessel bounds from the research-branch reference or cite an exact published derivation. Link the companion papers directly. Identify the second paper’s stronger dimension range at the same height, distinguish the quadratic sign obstruction from a counterexample to the conjecture, and add dated references and assistance credits.

**Limits.** I spot-checked numerical inequalities and the cited written arguments for coupling, scalar estimates, Bessel bounds and quadratic chart errors. I did not replay the arithmetic scripts, reprove the earlier aspect theorem, inspect previous reviews, run a proof assistant, or audit the rendered PDFs.

## Editorial follow-up, 22 December 2026

The angular proof now specifies the row distribution, phase labels, measure normalization and principal-angle estimate. The main text distinguishes the two uses of the power sums, states the profile identities and explains the coupling assumptions. The historical statements about the dimension range now identify later results.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1007/s40315-013-0013-3
