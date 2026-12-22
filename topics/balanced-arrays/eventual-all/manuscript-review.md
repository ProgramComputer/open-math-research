# Independent manuscript review of the uniform eventual theorem

Agent-assisted review, 22 December 2026. I read `paper.tex`, the main argument and the six appendix files at `a7e3b580`. The array definition agrees with [Alexandersson’s original question](https://github.com/PerAlexandersson/RealRooted/issues/2005).

**Assessment.** I found no substantive gap in the eventual conclusion under the stated earlier results. I checked the sequence reduction, angular localization, fixed-profile expansion, variance averaging, both end ranges, and the two changes of test radius. In the fixed-profile calculation the quartic terms cancel in the limit and the projected cubic has limiting variance $6/\beta$ before division by six. In the upper overlap the hole quota runs in the reverse direction. This accounts for the negative half-step in the occupied mean. Each join has a positive limiting log spacing. The argument leaves the finite residual range without an explicit uniform cutoff.

**Changes requested.**

- Restrict the abstract’s simplicity claim to $d\ge2$, define $D=\lfloor nr/d\rfloor$ before first use, and explain why the constrained torus and the common-rotation quotient have reciprocal factors of $\sqrt d$. State the retained mass and discarded Gaussian tail estimates when many odd phases contribute.
- In the small-slack arguments, [the cited scalar calculation](../very-tall/very-tall-upper-quota.md) gives the sufficient lower bound $d^2(n-1)/((e+d)(n+e+d))$. This already equals $(1+o(1))b/(h+b/d)$ for $e=nh$ and $h\to0$. Use it directly or justify the stronger intermediate logarithmic bound by integrating the derivative of the binomial log increment over each interval of length $d$.
- Remove the private-note label. Replace conditional wording about the fixed-profile input with direct references to its proof in the same manuscript. Add the missing date and credits and identify the precise supporting lemmas in the bibliography.

**Limits.** I checked the use of selected cited written estimates, including the angular comparisons and the scalar endpoint inequality. I did not independently reprove the earlier aspect theorems, check every external reference, inspect prior reviews, run a proof assistant, or assess the PDF.

## Editorial follow-up, 22 December 2026

The abstract now separates dimension one. The text defines the degree at the start, explains the quotient measure and the Gaussian truncation and locates the fixed-profile proofs in the assembled paper. No effective uniform cutoff is claimed.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
