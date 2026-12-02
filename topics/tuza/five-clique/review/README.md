# Independent peer review of the five-clique exclusion

**Verdict, 2026-12-02: accepted; no substantive gap found.** This agent-assisted review confirms the stated local theorem: every finite simple graph with maximum degree at most eleven, maximum edge triangle-codegree at most four, and a $K_5$ has a nonempty edge reduction. The conclusion uses the already reviewed dense common-neighbor reductions identified in the [parent proof](../README.md). It is a supporting theorem, not a full resolution of Tuza's conjecture. **Lean/Rocq verification: none.**

The reviewer developed the earlier paw experiment but took no part in developing this five-clique computation or its final per-side disjunction. This review was not blind. The assignment supplied the intended theorem and expected counts. The independent checker imports no submitted optimizer, catalogue, graph generator, or core table.

## Structural scope, including all five clique vertices

Assume for contradiction that $G$ has no nonempty edge reduction and contains a clique $K$ on five vertices.

An edge in zero triangles can be deleted. On an edge in exactly one triangle, pack that triangle and select its other two edges. Thus every edge lies in at least two triangles. By the previously reviewed dense exclusions, the four common neighbors of any codegree-four edge span at most three edges. This condition must hold at every edge, not merely at an initially selected edge.

Every edge of $K$ has three common neighbors in $K$, so at most one exterior common neighbor. An outside vertex adjacent to three clique vertices would be the fourth common neighbor of an edge between two of them. The other three clique vertices induce a triangle, and its adjacency to the third chosen vertex supplies a fourth common-graph edge. This contradicts the dense exclusions. Consequently each outside vertex has at most two clique neighbors, and exterior witnesses for different clique edges are distinct.

If unspiked edges $01,02$ meet, the independent Python check validates

$$
F=\{01,02\},\quad S=\{012,034\},\quad X=\{03,04,12,34\}.
$$

Every triangle on $F$ is internal to $K$, meets $X$, and every packed edge outside $F$ belongs to $X$. The unspiked edges therefore form a matching. Each of the five clique vertices has at least three spiked incident clique edges. In particular, after selecting any spiked edge $uv$, each endpoint has at least two other spiked clique edges. Their distinct witnesses are distinct private neighbors contacting the other three clique vertices.

This is the only conclusion about the remaining three clique vertices needed by the final argument. A global enumeration of five compatible rooted links is unnecessary: the same chosen spiked edge supplies both endpoint sides, and every possible labelled endpoint side is handled independently. The preliminary 33-root catalogue and pair enumeration are not dependencies of the theorem or this check.

For the chosen spiked edge, label its three other clique vertices $2,3,4$ and its exterior witness $5$. The common graph is $K_3\sqcup K_1$, since the witness cannot meet a third clique vertex. At each endpoint there are at most six private vertices. Contacts of $2,3,4$ are singleton sets or empty, are pairwise disjoint, and at least two are nonempty. Vertex $5$ has at most three private contacts, because its link degree already includes the opposite endpoint.

The argument may use the endpoint link component containing the opposite endpoint, retaining other components. Every contact just described lies in that component. For an included endpoint spoke, every possible common neighbor lies in the component: a link edge to another component would join them. Hence the local spoke codegrees and all triangles on the deleted spokes are complete even if other components are retained. In fact the component contains at least seven vertices, so maximum degree eleven and the usual exclusion of WKE components of order at most four already preclude a second component of order at least five. The proof does not require that additional observation.

## Exhaustive side domain

The independent Python driver examines all labelled simple private graphs at each order zero through six, keeps those of maximum degree at most four, and removes complete permutation orbits directly. It uses neither nauty nor the submitted degree-partition canonicalizer. It obtains class counts $1,1,2,4,11,34,122$, totaling 175. At order six its classes cover all 27,449 bounded-degree labelled graphs among all 32,768 labelled graphs.

For each representative, the independent C++ checker enumerates all labelled contact sets with the capacities and distinctness conditions above. It constructs the endpoint graph and applies only necessary local conditions: connectivity of the included link component, codegrees at most four, included endpoint spoke codegrees at least two, and absence of an observed codegree-four common set spanning at least four edges.

The last condition is safe on edges not incident to the endpoint as well. If the partial graph already exhibits four common neighbors, the global codegree bound makes that common set complete. Other edges may acquire additional ambient common neighbors; they are not rejected merely for having a locally small codegree. The minimum-codegree test is applied only to the included endpoint spokes, whose triangles are fully specified by their link component.

The independently counted admissible patterns by private order are $0,0,24,354,3258,22404,174048$, totaling 200,088. The domain includes additional side patterns that may fail other global consistency conditions. Including those extra patterns cannot omit an actual graph.

## Different optimization and direct positive checks

The submitted optimizer enumerates private triangle packings and matchings, then obtains the cheapest suitable private cover from an independent-set recurrence. The independent checker instead enumerates private triangle packings and every private vertex set $Q$ first.

For a fixed private packing $R$ and $Q$, the private edges outside $E(R)$ and $Q$ must form a forced matching. If they do, the checker extends it by an exact matching recurrence away from its endpoints and the private vertices already assigned to contact matching edges. It takes minima over all $Q$ containing the private endpoints forced by uncovered contacts. Contact matchings are separately enumerated, respecting disjoint endpoints and forbidden common tips. Its cost is

$$
|R|+|Q|-|M|.
$$

For every chosen positive witness it explicitly checks the private triangle packing, matching disjointness, avoidance of withheld tips, all private/contact edge-cover obligations, and the claimed cost. For every singleton case it also constructs the actual local triangle packing and cover, checks every edge and packed triangle, checks all endpoint triangles, and checks the budget and spent-edge conditions.

The independent code separately enumerates the five-vertex core-link matchings and covers, obtaining 114 boundary interfaces. Exactly 194,148 sides have a singleton certificate. The remaining 5,940 sides all have cost at most zero at state $64=16\cdot4+0$: the matching avoids common vertex $4$, and no common spoke is selected by the side cover. Every one of these transfer witnesses passes its direct check. The worst remaining cost is zero; there are no failures.

These counts agree exactly with the submitted computation. Because an explicit positive witness is checked for every admissible side, the acceptance does not depend solely on an optimizer's reported minimum.

## Composition and ambient safety

The independent Python driver checks the sole final pair template:

$$
S_0=\{014,234\},\qquad X_0=\{01,23,24,34\}.
$$

It covers all core triangles at either endpoint, has deficit zero, and spends only the common spoke to $4$ at each endpoint. All spent edges avoiding the endpoints are selected. Thus any two surviving side certificates compose, using the same distinguished common vertex. Both sides are enumerated with every labelled contact choice; no separate relabelling or compatibility assumption is imposed.

Private sets at opposite endpoints are disjoint, since all four common neighbors have already been named. Edges between those private sets create no triangle at either endpoint. Private packed triangles are edge-disjoint from their side matching, from the core triangles, and from the other side. All their edges are selected. Selecting the matching edges and private cover spokes gives the required budget.

Delete the endpoint spokes into the included components together with the selected edges. Any triangle using a deleted unselected spoke stays within the corresponding component and is covered by the constructed certificate; triangles using a selected edge are covered immediately. Every packed edge has been deleted. This is the ambient-safe edge reduction claimed in the statement. If one side is singleton-reducible, its analogous one-component edge reduction already suffices.

## Reproduction and limits

From the repository root:

```sh
python3 topics/tuza/five-clique/review/replay.py
```

The [driver](replay.py) and independently written [cover-first checker](cover_first.cpp) require Python and a C++17 compiler. They compile in a temporary directory and use no external graph generator or producer data. [The saved result](results.json) records counts, input-independent coverage, elapsed time, and checker hashes. To replace that result after an intentional checker change, add `--report topics/tuza/five-clique/review/results.json`.

This is an independent agent-assisted mathematical and exact computational review. It verifies the original five-clique statement conditional on the cited earlier dense exclusions, whose recorded independent reviews are separate. It makes no Lean/Rocq, independent proof-assistant kernel, full Tuza resolution, or priority claim. Kandasamy's endpoint and edge-selection framework in [arXiv:2610.15269v1, §§2–3](https://arxiv.org/html/2610.15269v1#S3.SS3), and Puleo's reduction definitions, are antecedents; this check does not re-audit their broader theorems.
