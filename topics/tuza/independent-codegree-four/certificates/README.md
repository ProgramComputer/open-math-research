# Positive three-center reduction witnesses

This bundle contains 368 explicit triangle packings and edge covers for the selected sparse-regular three-center models. It contains no heuristic search or optimization dependency. **Lean/Rocq verification: none.**

From the repository root, run the read-only checker:

```sh
python3 topics/tuza/independent-codegree-four/certificates/check.py
```

Python's standard library is sufficient. The checker writes no files. [Recorded results](results.json) report 368 passing representatives, split into 24 at angle $(0,(0,5))$ and 344 at angle $(1,(0,4))$. Every certificate has cover size exactly twice packing size, with between twelve and sixteen packed triangles.

The [side file](model-sides.json) contains 123 canonical edge lists on nine local vertices: three tips for the lower-labelled other center, three for the higher-labelled other center, and three private vertices. The [positive witness file](positive-witnesses.json) is keyed by comma-separated triples of zero-based side IDs, in center order $0,1,2$.

The global model has centers $0,1,2$, tip groups $01\mapsto\{3,4,5\}$, $02\mapsto\{6,7,8\}$, $12\mapsto\{9,10,11\}$, and private groups $\{12,13,14\}$, $\{15,16,17\}$, $\{18,19,20\}$. The centers form a triangle and each pair-tip group joins its two centers. The three side edge lists determine all remaining edges visible in a center link.

The checker reconstructs each 21-vertex model and validates the complete three-center reduction:

- every center has eleven neighbors and a triangle-free, four-regular link;
- every packed triple is a triangle and packing triangles share no edges;
- the selected edge set exists and has size at most twice the packing;
- **all thirty** edges incident with the three centers are marked;
- every triangle using any marked edge meets the selected set;
- every packed edge outside those marked edges belongs to the selected set.

It then adds all 54 unspecified edges invisible to the three center links and repeats the full marked-triangle coverage check. These are edges between distinct private groups and from a private group to its opposite tip group. Thus every compatible subset of hidden edges is covered. Vertices outside the displayed model have no edge to a center, because the full center neighborhoods have already been specified.

The center-zero angle is also checked directly by rooted graph isomorphism, rather than trusting a label from the model-generation run. Type zero is `J?B@xzoyEo?`, with angle roots $0,5$; type one is ``J?bFF`wN?{?``, with roots $0,4$. Both orientations are allowed.

These checks establish the positive certificates themselves. They do not establish that the bundle covers every fixed-angle compatible orbit, nor do they prove the global choice of a triangle with that angle. Those are the responsibilities of the separate model producer and the parent proof. No full Tuza result or priority claim is made by this bundle alone.
