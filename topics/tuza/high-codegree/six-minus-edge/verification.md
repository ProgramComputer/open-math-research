# Verification of five-clique intersections

**Claim checked.** Let $G$ be an edge-minimal counterexample to Tuza’s inequality among finite simple graphs. If its maximum degree is at most eleven and each edge is in at most five triangles, then any two distinct five-cliques have at most one common vertex. The main finite step excludes an induced six-clique missing one edge in every ambient completion. The prior six-clique exclusion and the prior bound of three common neighbors per triangle enter separately. [Proof](proof.md) · [Six-clique exclusion](../six-clique-incidence/README.md) · [Triangle bound](../three-common-neighbors/README.md)

**Formal verification is ⬜ None.** The argument received independent agent-assisted mathematical and computational review. The checks use integer counts, explicit finite graphs, matchings, edge purchases and coverage tests. The reviewer reconstructed the admissible center neighborhoods and compared the graph argument with the final intersection statement. The review in the empty case also supplies a shorter proof using just two central packing choices. [Empty case](unspiked/README.md) · [Mixed cases](review-mixed/README.md) · [Complete case](review-six-spikes/README.md)

| Exterior spike graph on the four centers | Certificate checked | Outcome |
| --- | --- | --- |
| No edges | 458,752 oriented words before filtering. The two surviving assembled graphs require 15 and 37 terminal reductions. | Every ambient completion covered |
| One through five edges | All nine isomorphism types. 521 price splits, 167 binary partitions and 150 terminal nodes. | All 838 nodes verified |
| Six edges | 181 oriented core choices. 605 price splits, 402 binary partitions and 320 terminal nodes. | All 1,327 nodes verified |

For the ten nonempty spike graphs the reviewer independently priced a wing by decomposing a packing into triangles on the rim and a matching coned to the center. The additional spoke purchases are computed by minimum vertex cover. The checker tests each central packing, the designated purchases and the permitted relabelings. At each split, uncovered products must occur among strictly smaller children. It therefore suffices that the displayed prices dominate the costs of every actual wing in its orientation. The two implementations may use different one-center reductions before making that comparison. Their raw survivor counts are specific to those choices. The producer starts with 155,848 baseline site words. Domination covers 311,640 tip orientations. At 28 one-spike sites the two remaining orientations each have an explicit three-triangle, six-purchase reduction. The independent mixed checker instead uses its selective one-center test at spike degree one. [Mixed review and counts](review-mixed/README.md) · [Complete review and counts](review-six-spikes/README.md)

Run the independent checks from this topic directory with Python 3.10 or later and a C++20 compiler. The review used Python 3.13.5 and Apple Clang 21.0.0. Run Python with assertions enabled.

```sh
python3 -B unspiked/run.py
python3 -B review-mixed/run.py review-mixed/literals
python3 -B review-six-spikes/run.py six-spikes
```

The following are the separate producer replays for the nonempty cases.

```sh
python3 -B mixed/check.py
python3 -B six-spikes/check.py
```

The initial Ubuntu replay exposed a missing standard header declaring the 64-bit mask type in the empty-case checker. The corrected source includes that header explicitly. The local replay produced the same transcript. [Initial compiler diagnostic](https://github.com/ProgramComputer/open-math-research/actions/runs/48971826482)

The cap on triangle multiplicity rules out an intersection of exactly two vertices. The prior triangle bound rules out an intersection of exactly three. An intersection of four gives either a six-clique or the induced graph handled here. This exhausts intersections of distinct five-cliques that contain an edge. Whether a single five-clique can occur under these hypotheses remains open in this investigation. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)
