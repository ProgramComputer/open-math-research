# The last two house neighborhood pairs

The closed neighborhoods of two adjacent centers are given in [the source rows](pairs.json). They are original indices 1481 and 1586 in the 1,587-row house catalogue. For each pair the third center is their common neighbor labelled 4. Subject to the stated closed neighborhoods, every degree-eleven, book-five completion in an edge-minimal counterexample admits a three-center packing and cover reduction.

The [independent catalogue review](../review/README.md) checked the connection of these rows to the full house enumeration. No Lean or Rocq coverage is claimed.

## Why the finite test suffices

The two old links fix eight neighbors of vertex 4. They are the two old centers and six anchors. Of the edges among these eight neighbors, only four are undetermined. Each is between a private parent at one old center and a private parent at the other. The checker tries all sixteen choices. The remaining neighbors of vertex 4 form a set $W$ of at most three vertices. None can neighbor an old center, since its complete link has already been specified.

A zero-degree slot represents an unused position in $W$. Every used slot must have degree between two and five in the link of vertex 4. The same bounds apply to the total link degree of each anchor, counting its known neighbors. Book number five supplies the upper bound. In an edge-minimal counterexample, an edge contained in a unique triangle reduces by deleting that triangle's three edges, packing the triangle, and selecting its two other edges. An edge in no triangle can be deleted for free. This gives the lower bound. Sort the three anchor-incidence masks, and try all fresh-to-fresh edges. This includes every possible link up to a permutation of $W$.

An old certificate gives edge-disjoint centered triangles $P$ and edges $X$ hitting all old triangles through a center. Every edge used by $P$ lies in $X$ or is incident to a center. Let $B$ be the anchors whose spokes at vertex 4 are used by $P$, let $F$ be the anchors whose spokes belong to $X$, and let $d=|X|-2|P|$.

The still-unchecked centered triangles have the form $4uv$, where $uv$ is an edge of the completed link with an endpoint in $W$. Choose $Q\subseteq W$ whose spokes to vertex 4 are selected. Let $U$ be the new rim edges whose ends both avoid $F\cup Q$. A matching $M$ among the rim edges with an endpoint in $W$, avoiding vertices of $B$, adds one packed triangle at vertex 4 per matching edge. Add all rims in $U\cup M$ to the selected edges. This hits every remaining centered triangle and includes the rim of every new packed triangle. The resulting deficit is

$$
d+|Q|+|U|-\sum_{e\in M}\bigl(1+\mathbf 1_{e\in U}\bigr).
$$

The checker tries the subsets $Q$ and tests whether a matching provides sufficient saving for a nonpositive deficit. Every edge used by the combined packing is selected or incident to a center. Delete the selected edges and all edges incident to the three centers. The packing extends by the certified triangles, while a transversal extends by the selected edges. Edge-minimality gives the contradiction.

## Replay

[The Python verifier](verify.py) checks the old packings, covers and the resulting signatures. [The C++ checker](check-local.cpp) enumerates fresh-neighbor graphs and matchings using integer arithmetic. The two certificate files have [252 old templates for pair 1481](1481.jsonl) and [203 for pair 1586](1586.jsonl). Both cover all 2,008,577 degree-bounded representatives over the sixteen choices of known-parent cross edges.

```sh
python3 verify.py
```

To compare the two stored rows with the 1,587-row source catalogue, pass its file path using `--catalogue`. The checker compiles in a temporary directory and requires a C++20 compiler. Both the recursive matching check and a separate dynamic program were run. A separate [reviewer](../review/README.md) reconstructed the fresh matching and selection for every representative.
