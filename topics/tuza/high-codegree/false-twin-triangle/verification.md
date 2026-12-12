# Verification of the false-twin exclusion

The argument applies to a pair of nonadjacent degree-eleven vertices with identical neighborhoods. Each edge of the graph is in at most five triangles and five four-cliques. In the common link, the three distinguished triangle vertices partition the other eight vertices by their unique adjacency. The three part sizes must be $3,3,2$. No maximum-degree bound is needed for other ambient vertices. **Lean or Rocq coverage is ⬜ None.**

| Check | Outcome |
| --- | --- |
| Domain | Twenty isomorphism types of the within-part graphs. Each has $2^{21}$ masks for cross-part edges. |
| Necessary filters | 245,516 admissible orbits representing 5,128,781 cross-edge masks over the twenty normalized types. |
| One-apex reductions | 148,240 orbits. |
| Two-apex matching reductions | A further 97,271 orbits. |
| Final five orbits | The five explicit reductions each pack 12 triangles and buy 24 edges. They cover the remaining 49 masks. |
| Independent agent-assisted replay | Reconstructed the thirteen-vertex graph, checked every orbit and all literal images, and verified that each unselected packed edge has its whole link accounted for. |

Run the following commands from this directory. The second program uses a separate implementation of the graph census and the reductions.

~~~sh
python3 -B check.py
python3 -B review/run.py
~~~

The multiplicities in the table count raw cross-part masks after normalization of the within-part graph. They do not count labelled ambient graphs. [Producer counts by type](expected.tsv) · [Independent review](review/README.md)

The literature screen on 2026-12-12 included searches for “Tuza triangle packing covering false twins”, “nonadjacent twins triangle packing cover”, and the corresponding indexed GitHub and X queries. The existing issue records earlier bounded-degree sources. No matching external theorem was located. Coverage of non-indexed and differently named results remains uncertain. [Bounded-degree eligibility note](../../eligibility.md) · [Original conjecture](https://doi.org/10.1007/BF01787705) · [Recent general bound](https://arxiv.org/abs/2612.12882)
