# Independent manuscript review of the fixed-cap classification

Agent-assisted review on 22 December 2026. I read the classification manuscript and the seven companion manuscripts independently of the formal sources and earlier reports. I checked the mathematical argument and exposition. I did not audit the correspondence with the formal theorem.

**Finding.** The five positive results have the required graph, weights and counting convention. The negative results produce a row with a nonreal zero for every larger finite cap. The unrestricted theorem therefore has a different quantifier from the finite-cap classification. The paper explains why a single fixed witness cannot suffice. I found no gap in the stated mathematical conclusion.

**Counting and finite signs.** The marked component must occupy an interval of columns. Two disconnected marked frontier parts must both continue until joined. A completed mark cannot have an edge to a vertex outside that component. These conditions also allow a singleton, whose zero size makes it irrelevant to the correction. The strict edge-count bound prevents double subtraction. I transcribed the printed matrices and read the witness table and rational key directly from the manuscript. I independently computed all 260 negative tests using a component-size transfer for caps six through eight and a marked transfer with degree-two Taylor coefficients for the others. All 257 marked cases meet the strict edge-count condition.

**Large caps.** I checked the pole argument, the geometric sums bounding the omitted widths, the logarithmic moment comparison and the final index bounds. In particular the marked correction is used only within the width window after discarding other terms. The free lower bound on the disk rules out a vanishing amplitude. The residue formula and perturbation estimate therefore give analytic logarithms with the required branch. I recomputed the three weighted transfer bounds and the rational moment constants by expanding the printed resolvent through degree six. They agree with the stated enclosures. I also checked the numerical margins in the last comparisons. I did not separately reproduce every interval arithmetic enclosure.

**Readability.** Explain that the cap-six example alone does not establish failure for all larger caps. State the finite range as six through 265. The example at cap eight and width eight is an extra calculation, since the printed table uses width seven at cap eight. Label it as such or use the listed witness. The distinction between the analytic manuscript proof and the alternative formal route is helpful.

## Editorial follow-up, 22 December 2026

Table 1 uses width eight for cap eight to agree with the audit. The width-seven witness is a separate example. The finite range starts at six and ends at 265. The text separates the cap-six disproof from the argument covering every larger cap.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
