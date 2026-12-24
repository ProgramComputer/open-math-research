# Independent review of the proposed $215/81$ bound

Agent-assisted blind review, 24 December 2026. I reviewed the anonymized note whose SHA-256 digest is `e3849ecb352642f4d355201f49b5b39a61efec0ab274df3225dd121671dd1fa4`. I had no role in developing it.

## Judgment

The proposed sharpening gives $81\tau(G)\le215\nu(G)$ for every finite simple graph, using the intermediate graph estimates in [AaKanrui's 15 December 2026 proof](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza). I found no mathematical gap in that deduction. The draft should make the choice of a single configuration explicit. Applying the averaging argument to arbitrary regrouped outcomes would require a further justification, and the cited proof already avoids that issue.

The [published abstract of Zsolt Tuza's 1990 paper](https://doi.org/10.1007/BF01787705) asks for a cover of size at most $2k$ whenever at most $k$ pairwise edge-disjoint triangles can be packed. Taking $k=\nu(G)$ gives the exact conjecture, and conversely $\nu(G)\le k$ gives its original form. The new coefficient improves $624/235$ by $19/19035$. It exceeds two, so the original conjecture remains unresolved. The case $\nu(G)=0$ has no triangles and requires no selection.

## Fixed configuration and grouping

The pinned source defines the two extrema using graph edges and three-vertex cliques in `Graph.lean` and `Parameters.lean`. Its `Optimal` includes the four global lexicographic hypotheses of [Nguyen Minh Vuong, §1.2](https://arxiv.org/pdf/2612.12882v1#page=2). Follow `Final.lean` up to the choice of a triple maximizing face score and one greedy grouping. These exist by `score_optimal_exists` and `optimal_greedyGrouping`. Fix both before coloring. At each step all remaining pages containing the chosen side form a group, and no remaining side occurs more often. The selected subset *within* that group has no role in removing the group, computing the singletons or forming the hinge set.

Let $J$ count distinct private singleton hinges. They form the image of the $b$ private singleton sources, so $J\le b$. The theorem `FaceStats.grouped_score` in `SingleMarks.lean` gives $4J\le 2v+2c_u+3c_3$ for **every** greedy grouping of the maximizer. The state has $D_0=D=j-J$ by `FaceState.lean`. Hence the critical term is $v+c_u+3c_3/2-2J\ge0$ for this same state. The final certificate distribution in `FaceCounts.certificate` is a point mass. The earlier face comparison uses the original hinge count when changing faces. One cannot simply recompute it after each change and invoke that comparison again.

## Coverage and expected costs

I checked the interface between [Vuong's Lemmas 4.3 and 5.2](https://arxiv.org/pdf/2612.12882v1#page=12) and the pinned `CheckClassification.lean`, `GroupInduction.lean` and `InitialRules.lean`. A surviving two-blue triangle requires a private rule or a two-gate rule. Use the fixed relation `GatePair` before coloring. It includes every pair that can require coverage. Assign each pair to the first group containing either source. Both sources are still present at that step. A contact through the center has both sources in that group. Every other contact assigned to this group and incident to a selected source uses its one remaining side. If a dangerous contact uses an unselected source in the group, that source supplies a crossing gate.

Write $q$ for the size of the group, reserving $d$ for the page-cover slack. Costs are eight times expected numbers of edges under independent fair vertex colors.

* For $q=2$, a private source costs three. A nonprivate source costs at most two on its other side. If there is an internal contact, both sources are nonprivate, and it costs two more. This gives at most fifteen including the center. [Xidan Song, §2, equation (5)](https://hexagonmath.org/pdf/2612.00916v1#page=2) already retains this saving from Vuong's calculation.
* For $q=3,4$, the other side of a selected nonprivate source occurs in at most $q$ surviving pages, including its own. For its $i\le q-1$ partners, `ContactData.align` fixes the tail and the gate of the selected source. The partner gates have distinct heads, all different from both endpoints of the selected gate, by edge-disjointness and looplessness. Conditional on that gate crossing, the probability that every partner gate fails to cross is $2^{-i}$. The cost is $4(1-2^{-i})\le7/2$, including the zero-partner case. Private sources cost at most three. The internal cost on the three selected pages is at most three by `Interior.three`. Thus $9+8(q-3)+3(7/2)+3=8q-3/2$. Sum these costs before using the integer budget $8q-1$.
* For $q\ge5$, the contact graph through the center is triangle-free by `GatePair.no_triangle`. If every triple had at least two contacts, the complement would be a matching. On any five vertices one could then choose three from different complement components, giving a triangle of contacts. Choose a triple with at most one contact before coloring. Its internal cost is at most two. The other costs give $9+8(q-3)+12+2=8q-1$.

Every required contact is still hit for each coloring. There is no independence assumption between different rules. The source's `Rate` in `Selection.lean` bounds the total over all colorings, allowing a rule to use five color bits. Let $y$ count groups and $l$ count singleton groups. The original singleton rules still cost at most $b+2J$. Consequently the group selector with cost $W$ for $s$ single sources satisfies

$$
W+9y+(y-l)\le 8s+l+b+2J.
$$

## Numerical check

The two boundary schedules can use this same selector and grouping. Let $z=y-l$, $h$ count repeated sources, $t=\tau(G)$ and $T=m-p$. The first schedule charges $2(u-x)$ by `Boundary.x_add_charged`. Its original slack after substitution in `ColoringBound.lean` is exactly

$$
30k+6a+12p-14t-8h-9y+l+b+2J-2\alpha-2x=g.
$$

Thus $g\ge z$ for the chosen graph state **after** averaging vertex colors. The second schedule still gives nonnegative charge slack. The hypotheses of `Optimal.double_bounds`, `Optimal.residual_bounds`, `Optimal.page_cover` and `FaceStats.grouped_gap` all hold for that same state. The exact residual and page slacks give

$$
z=r+d+b-J+3t-8k+u+\alpha+5\eta-T.
$$

With $M=x-v+2\alpha+r-c_p-T+\sigma$ the nonnegative matching slack, direct expansion gives

$$
3g+r+4(\alpha+\sigma)-8t+21k
=3(g-z)+3(r+d+b-J)+15\eta+M+v+(u-x)+4(\alpha+\sigma-T).
$$

All terms on the right are nonnegative. The contribution in `Certificate.lean` contains $4g+53r+4\alpha+4\sigma$ and further nonnegative terms. It therefore bounds $8t-21k$ from above. Adding six times the nonnegative critical term gives $624k-235t\ge8t-21k$, or $243t\le645k$ as required.

I checked the linear identities by exact arithmetic on all fifteen coordinate unit vectors after substituting the definitions. As cross-checks, all 388 labelled triangle-free graphs on five vertices have the desired triple, and the four star costs for zero to three partners are $0,2,3,7/2$ by exhaustive coloring.

## Verification and exposition

This review checks the new mathematical deduction and the statements used from the cited sources. The pinned Lean theorem `Tuza.triangle_cover_bound` states $235\tau\le624\nu$. It does not cover the new selector or the stronger bound. I did not run a Lean build or an axiom audit. The new bound has no end-to-end formal proof in the reviewed materials.

For a standalone account, define the two extrema, distinguish group size from the slack $d$, specify the fixed contact relation and include the explicit slack identity. Distinguish averaging vertex colors from the earlier face-score comparison. The above references establish attribution for the ingredients. This review makes no priority claim.
