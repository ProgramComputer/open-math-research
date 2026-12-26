# Approaches to Tuza’s triangle conjecture

**Research notes, 24 December 2026.** For a finite simple graph $G$, let $\nu(G)$ be the maximum number of edge-disjoint triangles and $\tau(G)$ the minimum number of edges that meet every triangle. [Zsolt Tuza’s conjecture](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le 2\nu(G)$ for every $G$. It remains open. See [issue #343](https://github.com/ProgramComputer/open-math-research/issues/343), the [source and literature screen](../eligibility.md) and the [Tuza index](../README.md).

The [five-color proof](fans/README.md) uses partial list edge coloring. It combines simultaneous recolorings and two independent-set estimates to remove a four-vertex path obstruction.

See also the [six further approaches and review map](frontiers/README.md), including the finite Ramsey bound, joint payments by exceptional owners and limits of local proofs.
The [triangle deletion theorem](exposure/README.md) gives a specific reduction for any edge-minimal strict failure. One can choose a triangle for which each edge can be avoided by some maximum packing using both other edges. After deleting this triangle the remaining triangles form a single component under edge-sharing, with at most one additional edge on no triangle. Deleting any triangle leaves at most three components counting each such edge separately.

The [even cut theorem](owner-covers/parity.md) gives a strict bound $2\tau(G)<|B|+\alpha(K)$ for nonempty $B$ under a contact load bound and a condition on how alternating four-cliques intersect. The [maximum packing examples](owner-covers/exact-support.md) show that removing the intersection hypothesis can cost an additional $(1/2+o(1))\alpha(K)$, even when every optimal packing has the same support. These examples have $\tau/\nu\to3/2$. See the [parity review](owner-covers/parity-review.md), [graph review](owner-covers/exact-graph-review.md) and [probability review](owner-covers/exact-probability-review.md).

The [random cut and matching argument](owner-covers/adaptive.md) gives a strict factor-two bound if a maximum packing has no private pages and the triangles using exactly two packed edges have a triangle-free edge-intersection graph. The [mixed version](owner-covers/mixed-repair.md) pays for groups with a common edge separately. See the [review and reproduction commands](owner-covers/adaptive-review.md).

Choose any nonempty family of type 3 exceptional owners and type 2 exceptional owners having [two ordinary pages](owner-covers/multiple.md) or [at least nine pairwise nonadjacent tips](owner-covers/stars.md). Then $\tau(G)\le 2k+m-1$, where $k$ is the maximum packing size and $m$ counts unchosen exceptional owners. Thus at most one ineligible owner suffices for Tuza. An ordinary page has both its other edges unused by the packing. The independent tips can all lie in one star. In any counterexample every maximum packing needs at least two exceptional owners with at most 16 tips each, counting pageless owners as having zero tips. A [choice of cut](owner-covers/free-gain.md) gives additional savings.

The [ordered](owner-covers/layers.md) and [cyclic](owner-covers/cyclic.md) packing changes can also handle owners with no residual pages. With suitable routes at every owner, even when the routes form cycles, the designated bases alone give $\tau=\nu$. There is no general guarantee that the required routes exist. A [tree example](owner-covers/parity/README.md) rules out a stronger probability requirement for paying the remaining edges.

The [shared-edge and unique decomposition theorems](labels/README.md) give a cover bound for arbitrary numbers of small components after the two-owner purchases.


The [Hall expansion test](packing-units/interactions/expansion.md) detects sets of packed triangles that can be paid for together. The [spectral example](packing-units/interactions/cayley/proof.md) blocks both deletion rules on every maximum packing, even though all triangles have a common vertex. The [switching proofs](packing-units/interactions/switch/README.md) handle two different kinds of page choices without requiring sparse interaction.

## Three ways to lose information

**Restricting the cover.** Suppose each triangle contains exactly one marked edge. Make the unmarked edges vertices of $J$. Each triangle joins its two unmarked edges and takes its marked edge as color. A triangle packing is a matching with distinct colors. If $Y$ is the set of colors bought for a cover, the remaining cost is the vertex cover number of $J$ after deleting all edges in those colors. Thus [Jandhyala, equation (3)](https://hexagonmath.org/pdf/2612.03499v1#page=8) gives

$$
\tau(G)=\min_Y\bigl( |Y|+\mathrm{vc}(J-Y)\bigr).
$$

Forcing $Y$ to be empty can be expensive. [Question R](../rainbow-bound/README.md) imposes fractional load conditions on a properly colored triangle-free graph. An abstract 18-vertex instance has vertex cover number 11 and rainbow matching number 5. The [Lean disproof of R](../rainbow-bound/README.md) verifies the two bounds needed for [#630](https://github.com/ProgramComputer/open-math-research/issues/630). This instance has no triangle realization. The separate [sharp bound of four](../support-bound/README.md) applies even to graph realizations. In that family the optimal fractional triangle cover is unique. If an integral cover can use only edges of positive fractional weight, its minimum size divided by the maximum packing size approaches four. The unrestricted cover still satisfies Tuza’s inequality in this family. The sharp bound has a written proof and [agent-assisted review](../support-bound/report.md), with no Lean or Rocq check.

**Discarding absolute values.** The [simultaneous boundary theorem](duality/losses/README.md) shows that every pair of deletion-loss functions satisfying the local conditions occurs in one graph, even with arbitrarily high edge codegrees. A numerical example survives all 8,388,607 proper local deletions but fails by one at the full graph. The losses leave two additive constants undetermined. Proving an absolute slack bound for every realization is the missing step.

**Ignoring compatibility.** After deleting an edge $uv$ in a hypothetical edge-minimal counterexample, take a common neighbor $x$. Some maximum triangle packing uses $ux$ alone among the two spokes. Another uses $vx$ alone. Moving between these choices changes at least four edges in the two stars. The [two-terminal Lean theorem](../star-exchange/README.md) checks this necessary condition. The [nine-vertex example](polyhedral/README.md#obstruction-to-weakened-hypotheses) shows why avoiding each edge separately gives too little information. A remaining question is whether equality $\tau=2\nu$ in the residual graph can force a maximum packing whose used terminal edges all lie in one minimum cover.

## Packing structure and graphic matroids

The [clique decomposition and spanning tree](packing-units/README.md) use one maximum packing. Outside the four- and five-clique pieces, [at most four exceptional packing members](packing-units/interactions/four/four.md) suffice for the inequality. A [graph of unpaid demands](packing-units/interactions/cycle.md) admits one cycle per component, with no bound on the number of components. The obstruction to extending this orientation argument is a component with more edges than owners. The [page marking method](packing-units/interactions/active/marking.md) can still handle dense demands under separate hypotheses. In the residual graph, prescribing two exact paths can fail even when another choice on the same terminals succeeds. The [tree argument](packing-units/tree.md) uses the rank of a graphic matroid. It does not guarantee that witnesses for different packed triangles can be used together.

## Research map

ProgramComputer developed these research notes with Codex assistance. All reviews listed here are independent and agent-assisted. **Pending** means the mathematical argument awaits independent review, even where finite checks have passed. **Formal verification of the notes in this folder is ⬜ None.** The linked Lean results above have separate statements and records. No priority claim is made.

| Area | Result or obstruction | Review |
| --- | --- | --- |
| [Topology](topology/README.md) | A matching complex handles shared colors. In the specified exceptional components one can reserve one or two edges when at most nine colors overlap at each step. [Larger reservations](topology/mixed/README.md) permit nineteen or a dense palette condition. [Modified chains](topology/chains/README.md) permit every color to be shared at multiplicity at most three. | [First review](topology/review.md) and [extension review](topology/mixed/report.md), [chain review](topology/chains/report.md) |
| [Matroids](../pseudoforest/README.md) | A triangle cover independent in the bicircular matroid suffices. The complete graph on seven vertices has no such cover. | [Reviewed](../pseudoforest/blind-review.md) |
| [Integer polyhedra](polyhedral/README.md) | Projecting maximum packings onto two stars exposes a failure of symmetric exchange. A stronger condition couples the packing to a cover. | Pending beyond the separate two-terminal condition |
| [Statistical mechanics](statistical/README.md) | A partition function comparison is equivalent to Tuza’s inequality. A stronger derivative comparison holds for books, although equal charges on the three edges fail. | Pending |
| [Commutative algebra](algebra/README.md) | Ordinary and symbolic powers recover the two integer optima. Deleting generators and deleting variables lead to different odd-hole reductions. | Pending |
| [Spectral theory](spectral/README.md) | Orthogonal vectors for conflicting triangles give packing estimates in dimensions four and five. The complete graph on six vertices obstructs dimension four. | Pending |
| [Codes and designs](coding/README.md) | Binary incidence columns encode triangle triples. A joint cover rule for opposite edges handles adding any matching to a graph with no induced diamond. | [Blind review](coding/blind-review.md) |
| [Discrete geometry](geometry/README.md) | Skolem sequences yield disjoint triangles in powers of paths and a budget for edge edits. A two-interval ordering fails even after thinning complete graphs. | Pending |
| [Probability](probability/README.md) | Independent clocks round fractional matchings above three quarters at high support girth. [Two different cover tests](probability/extension.md) then give strict inequality when triangles exist. | [Blind matching review](probability/blind-review.md) and [cover review](probability/cover-review.md) |
| [Duality](duality/README.md) | Splitting a tight edge set’s boundary constrains packings and covers together. A three-edge boundary would force pairwise but no simultaneous cover compatibility. | [Reviewed](duality/review.md) |

[Reproduce the finite checks](checks.md). Each track states its hypotheses, limits and sources. The symbol choices in the individual arguments are local to those notes.
