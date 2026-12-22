# Independent manuscript reading

On 22 December 2026 a fresh agent read the converted manuscript against [Alexandersson’s ordered-partition conjecture, lines 421–429](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L421-L429). The theorem gives an existential size cutoff uniform in $j$ for each prescribed number of exterior ranks. Ordering by modulus among all complex zeros is justified by the disk counts.

I checked the gap decomposition, the tilted local estimate including bounded residuals, the two full coefficient tails, and the direction of motion at unchanged degree and at a carry. In the faster threshold regime I checked the composition estimate, the increment recursion and the exceptional constant term when $s/j\to0$. At an old root, subtraction of the multiple of the old polynomial controls the remainder on the scale $m/j$. This matters when the row change is smaller than the error in the root location. The extra constant at a carry is small on the same scale.

I compared the fixed-parameter cases with the [fixed-threshold theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/ordered-large-blocks/all-fixed-thresholds.tex) and the [bounded proportional window](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/ordered-large-blocks/proportional-window.md), including the latter’s positivity input for the squared short-block series. The subsequence split covers all growth rates. Taking $H+1$ ranks supplies the adjacent comparator.

Restrict the tilted probability identity to positive radii below the first pole of $T_j$. All radii used are in that range. Replace “fixed $m$” in the rollover conclusion with “unchanged degree” to distinguish a single step from a bounded-degree limit. I found no substantive gap in these arguments.

This was an agent-assisted review of the mathematical text. I did not reprove the cited fixed-parameter theorems, replay the illustrative examples, inspect PDF layout or verify later external claims. No formal verification is implied.

## Editorial follow-up, 22 December 2026

The revised argument restricts the tilt to the convergence interval and describes the consecutive step as a step with unchanged degree. The two enumerators agreed on 671 rows. The sign program reproduced the stated sample results, including the inconclusive tests. The subsequent uniform paper treats all ranks.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
