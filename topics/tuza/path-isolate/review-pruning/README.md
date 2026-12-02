# Independent review of the four-type P3-plus-isolate pruning

**Verdict: the pruning layer passes independent review.** Under the hypotheses below, every endpoint link component of a codegree-four edge with common graph $P_3+K_1$ belongs to one of the four listed types. Each survivor has order eleven and exactly two adjacent $P_3$ roots, each the middle common vertex of the other. The two spike-edge classes have no pair support between them.

This is an independent agent-assisted, non-blind mathematical and computational review, 2 December 2026. It checks the component catalog, singleton removals, labelings, relative pair tests, and global pruning. **It does not review the three-center composition. Lean/Rocq coverage is none.** No full Tuza resolution, priority conclusion, or realizability of a surviving type is asserted.

## Exact hypotheses and structural screening

Assume a finite simple graph has maximum degree at most eleven, maximum triangle-codegree at most four, no Puleo edge reduction, and every codegree-four edge has at most two induced edges among its common neighbors. The last condition holds when an edge maximizing this common-neighbor density has density two.

No edge has codegree zero or one: each case has an immediate edge reduction. A retained link component therefore has minimum degree at least two and maximum degree at most four, is connected, and has order at most eleven. A $P_3$ root has degree four, so its component has order at least five.

At a degree-four link vertex, its four neighbors are exactly the common neighbors of the corresponding endpoint spoke. They must span at most two edges. A link edge with at least three common link neighbors is also impossible: the cone endpoint is an additional common neighbor, and its three incident edges already give common-neighbor density at least three, or the codegree exceeds four. These are necessary ambient exclusions, not assumptions about unspecified exterior triangles on partially observed edges.

The independent driver scans `geng -cq -d2 -D4 n` at every order five through eleven and implements these structural tests separately from the producer. It selects 138,171 component classes having at least one $P_3$ root. Coverage up to isomorphism at these orders relies on nauty `geng`; this review does not independently reimplement that graph generator or formally verify its completeness. The exact command, executable hash and per-order counts are in [results.json](results.json).

## Singleton removals checked by positive certificates

The new [singleton checker](singleton.cpp) uses a matching-first algorithm rather than the producer's isolated-component and maximum-matching criterion. It enumerates every triangle packing $T$ within the link, then every matching $M$ after deleting $E(T)$. For a fixed $M$, it solves exactly for a vertex cover $Q$ of all remaining nonmatching link edges incident with $V(M)$. A witness with $M\ne\varnothing$ and

$$
|T|+|Q|\leq|M|
$$

gives a reduction marking the endpoint spokes to $V(M)$: pack $T$ and the endpoint triangles on $M$, select $E(T)$ and $M$ and the spokes to $Q$. Every triangle on a marked spoke is covered, every packed edge outside those spokes is selected, and the budget holds. This uses [Puleo's edge-reducibility definition](https://arxiv.org/pdf/1308.2211v3), Definition 4.2, printed page 9.

The Python driver directly validates all **136,428 removal certificates**, including their triangle packing, matching, cover inequality and coverage at every marked spoke. Thus no component is discarded merely on an unexamined negative search result. The remaining 1,743 classes exactly match the producer's catalog: 45 of order nine, seven of order ten, and 1,691 of order eleven.

## Roots, label permutations and pair support

There are 4,593 $P_3$ root occurrences. The middle and isolated common vertices are fixed by the rooted common graph; its two path endpoints can be exchanged. Both orders are enumerated for every root, giving 9,186 labelings and 8,157 distinct side keys. The driver checks the complete root sets, labeling associations and side keys against the producer's data. Private vertex relabeling need not be separately enumerated, since matching and cover costs are invariant under it.

The new [pair checker](pairs.cpp) independently recomputes every one of the 256 boundary entries on all 8,157 sides. It enumerates all triangle packings within the private/contact graph, all remainder matchings, and exact private vertex covers. It does not import the producer's fixed-$Q$ matching routine. The core table is independently rebuilt by checking all subsets of the eight core triangles and all core edge covers, giving 21 packing edge states and 5,376 boundary choices, without using the producer's dominated-state compression.

All **33,272,403 unordered side pairs**, allowing repetition, are checked. Exactly 425 lack a nonpositive certificate in this interface; the failure relation matches the producer's relation after independently remapping the side keys. The core table includes the endpoint swap, so checking unordered pairs loses no orientation.

A passing pair supplies an ambient-valid reduction even with unspecified cross edges between the two private sides: such an edge cannot lie in an endpoint triangle. Every packed nonspoke is selected, and all marked endpoint-spoke triangles stay in their retained components. A failed pair is retained only as a possible compatibility, not asserted to be realizable or irreducible.

## Global fixed point and its scope

For every component type and every one of its $P_3$ roots, form the set of partner types appearing in the pair-failure relation under some permitted labeling. Remove a type if any of its roots has no remaining partner. The independent synchronous pruning gives

$$
1743\longrightarrow8\longrightarrow6\longrightarrow4.
$$

This is a sound necessary-condition argument. Any actual irreducible graph starts inside the catalog. At each root its actual neighbor has another catalog component of the same kind and must lie in the pair-failure support; otherwise the passing pair certificate would reduce the graph. Inductively, no actual component type is removed during pruning. Combining multiple possible root labelings by union enlarges support and cannot cause an unsound elimination.

The four survivors are:

| Type | Graph6 | $P_3$ roots | Spike edge | Supported survivor types at either root |
|---|---|---|---|---|
| A | ``J?`adgymC[?`` | $0,4$ | Absent | A, B, C |
| B | `J?b@bTYlDg?` | $0,5$ | Absent | A, B, C |
| C | `JCOf?zofBW?` | $0,3$ | Absent | A, B, C |
| D | `JCOfBfKNCw?` | $6,7$ | Present | D |

All four have order eleven, so in an actual graph their component fills the endpoint's entire neighborhood. Direct inspection independently verifies the two adjacent root vertices and their mutual path-middle relation. Their two shared neighbors are the universal leaves, and each root has one additional, distinct spike.

Consequently the edges whose common graph is $P_3+K_1$ form vertex-disjoint triangles: if $xy$ is such an edge, the other root $z$ in the link at $x$ is the middle common vertex; in the link at $y$, the other root is necessarily the same $z$. Thus $xz,yz$ are also $P_3$ edges, and each of the three vertices has exactly those two $P_3$ neighbors. The common universal leaves and the separate isolated spikes on the three central edges follow from these rooted common graphs.

Pair support also forces the spike-edge flags to agree along every such central edge. Hence the three-center flag patterns allowed by this pruning are only `000` and `111`. This validates that input restriction for the separate composition review, without checking the composition itself.

## Reproduction

From the repository root, with Python 3.10 or later, a C++17 compiler and nauty `geng`:

```sh
python3 topics/tuza/path-isolate/review-pruning/review.py --geng /absolute/path/to/geng
```

The driver regenerates the catalog, validates every singleton certificate, recomputes the profiles and pair relation, and independently performs the fixed point. It imports no producer code. If the original scratch `work/p3-compatible` data are available, it additionally compares the catalogs and pair failures exactly; these files are not needed to derive the four-type result. Intermediate certificates are stored under the sibling scratch directory `work/p3-pruning-review`. Source and producer-data hashes, counts and the checked output are recorded in [results.json](results.json).

The ambient arguments above are reviewed on paper; the arithmetic is checked by exact programs. There is no proof-assistant or independent-kernel coverage. The conclusion is the stated necessary four-type classification, not existence of an irreducible ambient completion or the final three-center reduction theorem.
