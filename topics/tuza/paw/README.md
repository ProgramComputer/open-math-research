# Paw common-neighbor cores admit a local edge reduction

**Independent agent-assisted review passed.** The separate reviewer recomputed all 63,873 private-side patterns, verified the 8,207 joint profiles, and reconstructed all 1,470 packing/cover rules. **Formal verification is ⬜ None.** [Independent report](../review/paw-peer-review.md) · [Independent results](../review/paw-independent-results.json)

Let $G$ be a finite simple graph in which every edge belongs to at most four triangles. Suppose $uv$ has exactly four common neighbors, inducing a paw: a triangle with one pendant edge. In each endpoint link, let $A_u$ and $A_v$ be the vertex sets of the connected components containing the opposite endpoint. Suppose each of $A_u,A_v$ contains at most six vertices outside the six-vertex core.

Then there is a nonempty edge set $F$, an edge set $X\subseteq F$, and an edge-disjoint triangle packing $S$ such that $E(S)\subseteq F$, $|X|\leq2|S|$, and every triangle using an edge of $F$ meets $X$. Thus Tuza's inequality for $G-F$ implies it for $G$.

Other endpoint link components may be arbitrary and remain untouched. In particular, endpoint degrees at most eleven imply the private-component bound, but are not required in the statement above.

See the [proof and exact quantifiers](proof.md), [compact positive certificates](certificates.json), and [verification record](verification.json). The construction uses core triangles, a matching through each endpoint, and occasionally one triangle through the two adjacent paw tips and their common private contact. That last move is needed: core triangles and endpoint matchings alone have an exact local obstruction.

From the repository root, run:

```sh
python3 topics/tuza/paw/verify_paw_reduction.py --geng /absolute/path/to/geng
```

Requirements are Python 3.10 or later, a C++17 compiler available as `c++`, and nauty's `geng`. Compilation and intermediate files use a temporary directory. The command recomputes the producer data and checks that the resulting positive certificate package equals the committed file. It checks all $2^{\binom n2}$ labelled private graphs at each $n=0,\ldots,6$ against the generated isomorphism classes, so completeness at these orders does not rely on trusting nauty.

The replay covers 63,873 side/contact patterns and 8,207 joint profiles. Its two frontiers have 49 profiles without a common-tip contact and five joint profiles with one. All 1,470 allowable frontier pairs have nonpositive deficit; seven selected rules use a contact triangle. There are 68 core packing-edge states, and the worst combined optimum is zero.

The C++ producer's calculations for all raw profiles are replayed. Separately written, matching-first Python code independently recomputes all 54 frontier representatives and directly checks all 1,470 assembled packing/cover certificates. It does **not** independently recompute every raw nonfrontier profile value. The ambient extension is proved on paper. This package contains no Lean or Rocq theorem, and its author performed these checks as part of developing the argument; a separate reviewer has since checked the raw profiles and all assembly rules.

The recorded generator comes from the [lonnen/nauty mirror](https://github.com/lonnen/nauty), revision `30199e042566a365834ae8979cd71ea1d74f0e2d`, with `./configure --enable-tls` and `make -j2 geng`, as identified in the parent verification record. This package does not independently establish that source provenance or rebuild nauty; it records the used executable's hash. Its exhaustive labelled-universe check verifies the required small-order generator coverage directly.
