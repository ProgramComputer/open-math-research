# Independent blind review of *A saving in every nonsingleton group of a triangle cover*

24 December 2026. Agent-assisted review. I read the anonymous paper before the accompanying Lean files. I received no author identification or previous verdict on this argument. The reviewed TeX has SHA-256 `9d8fea818bcdf9275fc80daaf4aca407fab7fcd806baf4d5c3b8fd152eab63f0`.

## Judgment

The argument proves $81\tau(G)\le215\nu(G)$ for every finite simple graph, using the cited graph estimates. I found no mathematical gap in the new argument. This is a partial result on [Tuza's original conjecture, abstract](https://link.springer.com/article/10.1007/BF01787705#Abs1). Taking $k$ to be the packing maximum gives the strongest instance of his formulation. His coefficient is two. The new coefficient exceeds two and improves $624/235$ by $19/19035$. The case $k=0$ is immediate. Formal coverage is partial.

## Mathematical checks

I compared the configuration with [Vuong v1](https://arxiv.org/pdf/2612.12882v1), §1.2, pp. 2–3, §4, pp. 10–12, and §5, pp. 13–15. The global lexicographic order, free side condition, and exclusions in the definition of a check triangle match Lemma 4.3. The manuscript uses $\ell$ for Vuong's $\lambda$. Vuong's packing size $\ell$ is $a+m$ here. [Song v1, equation (5)](https://hexagonmath.org/pdf/2612.00916v1#page=2) retains a unit for each two-page group.

1. At the first group meeting a two-gate contact, both pages are present. The shared side either removes both pages or is the other side of the page under consideration. For a fixed side the gate is fixed. All partner gates have the same tail, with distinct heads by edge-disjointness. The greedy degree bound therefore gives at most $q-1$ partners. Conditional on the first crossing, the other heads still have independent fair colors. I also enumerated all colorings for zero through three partners and obtained costs $0,2,3,7/2$ in eighths.
2. The center contact graph is triangle-free. A triangle would force a common tail at three gates and a red triangle on their heads. A path of two contacts costs three units by the same conditional probability calculation. On five pages the absence of a sparse triple would make the complement a matching with isolated vertices allowed. It then has three or more components, forcing a triangle in the original graph. I checked all 1,024 labelled graphs on five vertices. All 388 triangle-free cases have the required triple.
3. The three charges including the center are bounded by $15$, $8q-3/2$, and $8q-1$ in the stated cases. All contacts meeting an undesignated source are covered when dangerous by its crossing gate. Singleton hinges should be pooled over **all** singleton groups. One owner costs three units. Several owners of one hinge together cost at most four, bounded by their number plus two. This gives exactly the claimed total allowance.

## Imported estimates and their interfaces

I inspected source statements at [AaKanrui's pinned commit](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza/TuzaLean), including copies checked against the Git tree. I did not rebuild this external development. My judgment uses those results as cited lemmas.

- `Graph.lean`, `Optimal.lean` and `FreePages.lean` implement the stated graph extrema, triple and grouping. `ScoreOptimal.lean` only needs score maximization over residual packings for fixed $O,A$. A global score maximizer among ties satisfies this. The score in `FaceAverage.lean` is precisely $2v+2c_u+3c_3$.
- A one-gate contact has a red hinge outside $E(K)$ since it lies in $H$, avoids all selected bases, and all remaining packed edges there are blue. Conversely a private mark on a source gives the one-gate check triangle $azx$ since $ax$ is free and $zx$ is unoccupied. Its unique free page determines the hinge. Thus $b,J$ match `SingleMarks.lean` and `PrivatePage.lean`, including coincident hinges.
- `Tuza.FaceStats.r_exact` in `ResidualStats.lean`, `Optimal.page_cover`, `grouped_gap`, `grouped_score`, `sigma_exact`, `Optimal.double_bounds` in `MatchedSwap.lean` and `Optimal.residual_bounds` in `ResidualBounds.lean` give the quoted inequalities for the same triple and grouping. `Boundary.x_add_charged` identifies $u-x$. The second schedule uses the site count at most $r$.
- In `InitialRules.lean`, `Coloring.combine` requires every edge of the tested triangle in $E(O)\cup E(P)$ to cross. This includes its blue edges. Its red edge cannot be a source base because that edge would have to cross too. The free-page condition excludes precisely the forbidden dry gates. Hence this selector suffices. The `Rate` structure in `Selection.lean` only requires graph edges and the summed cost bound. Its natural-number budget can be $8s+\ell+b+2J-9y-z_{\ast}$ even when the actual expected cost in eighths is fractional.

For the substitution into `Certificate.lean`, every root meets $K$ since a missed root could extend $P$ at fixed $p$. Counting occupied blue edges gives $2k-c_p-c_u+c_3=a+3m-p$. Therefore $c_u=J+D+c_3-5\eta-\alpha-\sigma$, as in `FaceState.lean`. I checked the certificate identity, the $g-z_{\ast}$ difference and the elimination algebra by exact rational evaluation on all 15 coordinate vectors in $k,t,a,m,p,u,x,c_p,c_3,h,y,\ell,J,b,v$. In the two successive inequalities starting with $3k-t$, the differences are $u-x+v+M$ and $3(g-z_{\ast}+r+d+b-J)$, both nonnegative. The last comparison yields $243t\le645k$.

## Formal scope and readability

I ran `bash verify.sh` in the supplied Lean directory with Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The five declarations use only `propext`, `Classical.choice` and `Quot.sound`. In namespace `TuzaUniform`, `fiveVertices` checks the propositional choice. `starRate` checks the numerical upper bound through three partners, and `groupImprovement` checks arithmetic given budgets. `residualGain` assumes the coloring inequality and the slack equality. `fromCounts` assumes the gain and a weakened certificate among its numerical premises. None establishes the selector, its probability law, or the new graph theorem from graph definitions.

The local proof is readable. I recommend these changes before publication.

- Define the contact graph on all $q$ pages before designating the triple. Say explicitly that the singleton rule pools hinges across groups.
- State the private-mark equivalence, the occupied-edge count and the protected edge set above. Distinguish the natural budget from the expected cost and say “colors of five vertices” to avoid suggesting five available colors.
- Replace the nonexistent `FaceCounts.lean` bibliography entry. The relevant files are `FaceStats.lean`, `FaceAverage.lean` and `FaceState.lean`. Add the exact locations of the two matching and regional estimates given above.
- The anonymous source built with cached Tectonic resources. The log reported one underfull bibliography line, with no unresolved references or overfull boxes.
