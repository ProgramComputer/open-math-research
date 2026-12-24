# Independent review of incidence lifts and local covers

24 December 2026 · Agent-assisted, nonblind review · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

**Verdict.** The [realization and optimum theorems](../lifts.md) and the [local lower bounds](../local.md) pass mathematical review. They identify limitations of two proof strategies. They leave Tuza's conjecture open. This review covers the written arguments and finite checks, with no Lean or Rocq verification or priority assessment. The strip and twin theorems are outside this review.

I compared the graph definitions with the [repository's original source check](https://github.com/ProgramComputer/open-math-research/blob/07a420e0ff24daa595d212d923ed2fcd33f5d104/topics/tuza/eligibility.md) and [Krivelevich's fractional definitions and Conjecture 1, pp. 281–282](https://www.math.tau.ac.il/~krivelev/2.pdf#page=1). I could not retrieve a fresh copy of [Tuza's 1990 article](https://doi.org/10.1007/BF01787705). Every point must represent one edge, including edges on no triangle. Every graph triangle must occur once. A packing may reuse vertices, but it may use each point at most once.

## Incidence lifts

* The switched double of the tetrahedron gives a valid obstruction to realization without a further lift. Three blocks meeting on three distinct points force a fourth block on the same four original vertices. All six points then have both their incidences inside that four-clique. The connected switched double has eight blocks, so this is impossible.
* Parity is taken on the incidences of the **input lift**. Two paths joining the same vertices in the parity lift have identical parity vectors downstairs. For two points giving the same edge, the vectors from its two corners can overlap only at incidences of copies of that edge. Each such block has just one neighbor of that edge type. The support is therefore a union of stars with even degree required at each leaf block. It is empty. Its boundary identifies the points and the vector identifies the labels.
* A graph triangle has three distinct vertex types. The corner vectors sum to zero, so each used incidence involves two of these types. Even block degree at a corner forces both relevant incidences of a block above that base triangle. The bijection on each base incidence makes their point ends distinct across copies. The boundary therefore selects one block. Cancellation gives the same block at all corners, and each point label flipped at its selected incidence gives the same block label. Thus the reconstructed incidence relation is exact.
* The parity lift actually doubles finite girth. A projected nonbacktracking closed walk contains a cycle and must traverse each used incidence an even number of times. Its length is at least twice the base girth. A shortest cycle traversed twice lifts to a cycle of that length, since its first traversal changes the label. Forests already satisfy every finite girth requirement.
* Clearing denominators and extending partial incidence bijections works independently at each constraint. The cyclic cover allocation allows overlaps. The two projections of the product and all subsequent maps preserve local feasibility and normalized frequencies. The linear programs are feasible with finite optimum and rational coefficients. Strong duality and rational optimal vertices apply. Equal sizes of a legal integral packing and cover certify both optima by weak duality.
* Let $P,C$ be the pulled-back packing and cover in a component of sheet count $h$ over a connected base. Summing the local constraints gives $|P|/h\le\nu^\ast(G)=\tau^\ast(G)\le |C|/h$. The sum of the nonnegative differences $|C|-|P|$ is zero. Each component thus has the claimed normalized optimum. Its edges retain exactly its triangles. Individual projected frequencies may change when selecting a component.

[Vontobel, v2, Theorem 25, p. 13](https://arxiv.org/pdf/1012.0065v2#page=13) concerns rational local marginals on normal factor graphs. The equality constraints copy a variable to its incident constraints. [Ruozzi, §2.2, p. 1050](https://proceedings.mlr.press/v54/ruozzi17a/ruozzi17a.pdf#page=3) gives the graph and hypergraph covering definitions. Both are background. The written construction supplies its own proof, including the passage to a simple graph.

## Local obstruction

The degree argument for a reduced word uses a nonzero leading matrix coefficient. An element of extension degree $s+1$ cannot annihilate all entries of the difference from the identity for length at most $s$. Retaining all subsets of generators makes erasure a well-defined homomorphism. This proves the subgroup intersection rule. For three pairwise intersecting cosets, translating the first pair and retracting the third representative gives a common element. The triple intersection subgroup is trivial, so the element is unique. The layer, size, connectedness and girth claims follow.

The girth condition gives the full joint tree law around a block. The auxiliary random partitions are sampled after fixing the rule and radius. Deleting one point per uncovered block gives the independent-set bound with penalty one per block. Each layer has one block per three points. This accounts for the factor $1/3$ in the bound on $p$. The coefficient estimate has negative exponential rate at $d=45$ and the rate decreases thereafter. Truncation of a measurable rule changes a block probability by at most three times the point disagreement probability, so the same bound holds in the limit.

I checked [Backhausz, Gerencsér and Harangi, v2, Theorem 1, equation (3), p. 3](https://arxiv.org/pdf/1706.04937v2#page=3). The base $K_{3,d}$ is finite, simple and connected. The prescribed types give a covering map from the tree. The finite-state indicators and ordered block vectors are equivariant under its covering transformations. Each incident point indicator is determined by the corresponding block vector. Substitution gives $\sum_j H_j\ge(d-1)\sum_i H(p_i)$. The joint fair-cut law on each indexed triangle would require $2d\ge3(d-1)$. Thus this law is excluded for $d\ge4$, including in the closure by finite-state entropy continuity.

Two wording qualifications matter. The large-degree claim is about the **expected** fraction bought. For the existence of a legal marked limit at density $1/3$, choosing one edge class and sampling a uniform root suffices. To assert invariance under every layer-preserving automorphism of a finite example, one may also average over that finite automorphism group. The argument does not need an assumption that all such automorphisms preserve the three classes.

## Reproduction

Use Python 3.10 or later with the standard library and assertions enabled. From the directory containing `lifts.md`, run

```sh
python3 -B check.py
python3 -B review/recheck.py
```

Both printed `PASS` on Python 3.13.5. The [independent script](recheck.py) imports no code from the original checker. It assigns bits only to incidences outside a spanning forest. A closed walk even on these incidences is even everywhere because the remaining parity vector has zero boundary on a forest. This gives the same connected parity covers up to repeated components. The script joins pairs of edge ends directly and enumerates every triangle of the resulting simple graph.

* The script checked 1,478 cases. It tested all normalized two-sheet choices over every labeled five-vertex graph of incidence cycle rank at most three, all 64 choices over one $K_5-e$, and the identity choice over $K_5$. For identity choices the two sheets are identical, so it checked one.
* It tested simultaneous witnesses for the five-cycle with a universal vertex and for two different optimal covers of $K_4$. It checked all projected frequencies, componentwise values and actual incidence girths. The wheel reached girth 160 on 32 sheets with both optima 80. For $K_4$ both optima were 256 on 128 sheets and 384 on 192 sheets. The latter test attained the uniform cover of weight $1/3$ in projection, while each component projected to a cover supported on only two edges.
* It enumerated subsets of one partition at sizes $3,6,9,12$, checked the entropy signs at $44,45$ by rational arithmetic, and tested all 132 length-one and 11,616 reduced length-two products at $d=45$ using a cubic extension of the field of order 181. These are finite checks of the constructions. The universal conclusions rely on the proofs above.
