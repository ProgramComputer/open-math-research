# Scope and source comparison

26 December 2026 UTC. [Tuza's question](https://doi.org/10.1007/BF01787705) asks whether at most twice the maximum number of edge-disjoint triangles suffice as an edge budget to hit every triangle of a finite simple graph. See [Tuza, Example 1, printed p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2), [the general source record](../sources.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

The [obstruction](spine.md) concerns a stronger individual marginal condition in [Candidate T1 of AI Math Experiments](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). Candidate T1 asks only for a single cover inside the packed edges of size at most twice the number of packed triangles under the stated one-base hypothesis. Every graph in our family satisfies that conclusion. The [affine coupling](affine.md) allows unequal payments. It gives a sufficient test for the cover budget in a more general setting, with exactness only for the specified guards and affine forms.

## Comparison within the repository

The following comparisons use the research tree at [38dd42bb](https://github.com/ProgramComputer/open-math-research/tree/38dd42bb1a50cd474640e6ba86e8fe1d6d15cf00/topics/tuza/connections).

* The [transport calculation](../../frontiers/transport/coupling.md) gives the pair-only bipartiteness test and distinguishes fair payments from charging both a labeling and its complement. Proposition 2 in the [tree argument](spine.md) spells out the corresponding test with one triple, or many triples each using at most two components after discarding automatic constraints.
* The [switching example](../../packing-units/interactions/switch/README.md) has four packed owners and misses $svz$ when buying the hinges alone. There $sv$ is unused. No three-leg triangle survives. Its eight legs split into $\lbrace sx,vz,bx,tv\rbrace$ and $\lbrace vx,sz,ax,ds\rbrace$, and either side hits every pair. A uniform choice has fair marginals.
* The [mixed two-leg result](../../packing-units/interactions/two-leg/argument.md) permits paying compulsory legs twice across the two covers. It handles all pairs but leaves triples with two common-head legs and one connector for further work. Our triangle $zsv$ has precisely this form. In our example $sv$ is a leg and a whole path of pair constraints forces the parity conflict. None of the three legs is compulsory under that argument. Owners with absent hinges and owners with leg hinges both occur, so the [all-leg hypothesis](../../packing-units/interactions/all-leg/README.md) fails.
* The [type 3 theorem](../all-type-three.md) supplies the uncut purchases used in the affine test. Its numbering is by pages after deleting exceptional positions. The one-base owners in the tree example have type 2 under that convention. The [mixed one-page example](../multiple-review/README.md#5-what-fails-with-only-one-ordinary-page) is used with credit to the separate agent-assisted two-page review.

## Other obstructions

The following notes are by AI Math Experiments, at revision [c00eec62](https://github.com/pappa211/ai-math-experiments/tree/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems).

* The [arbitrary residual core](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_embedding.md) with core $K_6$ prevents a split of the canonical multicover into two covers. Its remaining triangles are all triples. Independently color every vertex with a fair bit and buy all legs joining like colors. This hits every triple and each leg is paid with probability $1/2$. Thus failure of a complementary split there leaves the fair-law question open in the presence of pairs.
* The [private fibre argument](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-19/notes/packing_routes_private_fibre_gate.md) uses two disjoint five-cycles and five separate edges to disprove an inference from degree conditions. That abstract pair graph is already nonbipartite. Its realization in a packing is not asserted.
* The [intersecting-page obstruction](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-19/notes/fresh_global_private_pair_gate_obstruction.md) imposes one payment per owner and drops the third choice in a triple. For the displayed eight-vertex core, the actual pair graph has the path $02,2b,2c,12$. Its endpoints therefore have opposite payment status in an alternating choice, and the unique original triple $01,12,02$ is met automatically. Mixing complementary alternating choices gives a fair cover law without the owner quotas.

## Search limits

Additional searches on 26 December 2026 UTC included the queries below, in addition to the [earlier source comparison](../../packing-units/interactions/two-leg/sources.md).

~~~text
site:github.com "Tuza" "type1" "bipartite" legs triangle complementary packing marginal mixed hinge
site:x.com "Tuza" "triangle" "type1" packing private pages bipartite coloring
"Tuza" all type1 two-leg three-leg marginals bipartite packing pure triangle mixed private pages T1 complementary legs proof
~~~

[Magicalliuning's parity argument](https://gist.github.com/Magicalliuning/d0b70fbe66e9acaa0ff98b17666ddc9a/50ac5b1145a3cb828a2760c1cee4d6232ad728d3) concerns restrictions on tight graphs. None of the examples compared above gives this particular obstruction with a tree of pair constraints and one triple. The supplementary X check used indexed results only. Search indexing is incomplete, and these comparisons establish no priority.

On 26 December 2026 UTC the coordinator also searched X directly in Chrome, using the Latest tab. The query `Tuza ("triangle components" OR "prescribed pages" OR "promotion" OR "tight graphs" OR "pageless")` returned unrelated posts in the results inspected. The query `"Tuza" (conjecture OR "triangle packing" OR "triangle cover") since:2026-12-11` gave an explicit no-results message. Search coverage is limited.
