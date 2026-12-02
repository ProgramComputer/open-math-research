# Peer review of the hereditary independent-codegree-four class

## Verdict and exact statement

The proposed partial theorem passes this independent mathematical and computational review. For a finite simple graph $G$, let $\nu(G)$ be the largest number of edge-disjoint triangles and $\tau(G)$ the smallest edge set meeting all triangles. The checked claim is:

$$
\Delta(G)\leq11,\qquad
\max_{uv\in E(G)}|N(u)\cap N(v)|\leq4,
$$

together with independence of $G[N(u)\cap N(v)]$ whenever $uv$ has four common neighbors, imply $\tau(G)\leq2\nu(G)$.

No substantive gap was found. This was an independent agent-assisted, non-blind review, 2 December 2026. The reviewer did not produce the supplied positive reduction witnesses or the original model/orbit enumeration. The independent replay uses its own matching-first singleton and pair computations, explicit third-wedge consistency, fixed-angle model construction, and colored-graph isomorphism search. **There is no Lean or Rocq verification.** This review does not establish priority or resolve the original general conjecture.

## Complete component domain, including small components

Assume temporarily that $G$ has no nonempty edge reduction in [Puleo's sense](https://arxiv.org/pdf/1308.2211v3), Definition 4.2, printed page 9. An edge in no triangles can be deleted. For an edge in a unique triangle, pack that triangle and select its other edges. Hence every edge has codegree at least two.

Every nonempty connected component $L$ of a vertex link has minimum degree at least two, maximum degree at most four, and order at most eleven. A degree-four link vertex has an independent neighborhood by the global hypothesis. A link edge cannot have three common link neighbors: together with the cone vertex they would form a codegree-four common set containing three star edges, or would violate the codegree bound.

The independent generator scan covers connected minimum-degree-two, maximum-degree-four graphs at every order three through eleven. Orders one and two are incompatible with minimum degree two. All four possibilities of orders three and four were explicitly removed by checked certificates; none was silently omitted. This addresses the small-component gap directly.

For a link triangle packing $T$, a matching $M$ in $L-E(T)$ and a vertex cover $Q$ of its nonmatching edges with $|T|+|Q|\leq|M|$, mark every spoke into $L$. Pack $T$ and the endpoint triangles on $M$; select $E(T)$, $M$, and the spokes to $Q$. The defect is $|T|+|Q|-|M|$, every marked triangle is covered, and every spent nonspoke is selected. This argument remains valid when other link components exist.

The portable singleton program enumerates $T$ and $M$ first and solves the remaining vertex-cover problem exactly, unlike the producer's fixed-$Q$ matching extension. The Python replay directly checks every removal certificate. Of 20,412 structurally admissible classes, 20,321 are removed without $T$ and three more with $T$. Exactly 88 remain: five of order nine, three of order ten, and eighty of order eleven. Thus every possible nonempty component is represented, including the subcubic components with no degree-four root.

Coverage up to isomorphism through order eleven relies on nauty `geng`. This generator has not been reimplemented or formally verified by this review. Its exact command and executable hash are recorded in [verification.json](verification.json).

## Safety of the lower-codegree spoke tests

The portable pair stage uses endpoint matchings and partial marked-spoke covers; it needs no packed side triangles. It considers every root at degrees two, three and four. At a root with a nonindependent common graph it retains every isomorphic common-neighbor bijection. At independent roots it evaluates the following valid certificates.

For a side matching $M$ and selected spoke set $Q$, every unmatched side edge incident with $V(M)$ must meet $Q$. Let $\delta=|Q|-|M|$, including selected common spokes in $Q$. If a core triangle $uvc$ is packed, the matching avoids $c$, and side edges incident with its unselected spent spoke at $c$ must also meet $Q$.

With $uv$ selected the combined defect is $-1+\delta_u+\delta_v$. Without selecting $uv$ it is $-2+\delta_u+\delta_v$, and the two selected common-spoke sets must cover the entire common set. Their overlap is allowed. These are exactly the conditions used by the independent implementation. Matching avoidance of $c$ is required even if its spoke is selected, since packed edges must remain disjoint.

With no packed core triangle and $uv$ unselected, active zero-cost states $(R,Q)$ must satisfy the two mutual inclusions saying that each unselected spent common spoke is covered on the other side. No empty-matching zero state is used as a certificate. The replay checks that no unhandled negative side defect or active zero state supported entirely away from the common set remains in the domain. Such a state would already supply a one-center reduction. With $uv$ selected, nonnegative side defects and its extra cost one cannot give another certificate.

The matching-first implementation checks all matchings and spoke masks. Every discarded map therefore has a valid partial-spoke certificate. Any unspecified edge between private sides lies in no triangle at either endpoint; every packed nonspoke is selected. These facts prove ambient safety of the tests. Keeping additional maps when no supplied certificate is found is conservative.

All isomorphic common-neighbor identifications are enumerated, including every permutation at an independent common set. The initial 88-type problem has 955 roots and 3,364 oriented wedges. The independent matching-only tests leave 151,308 maps. The portable replay does not depend on a separate precomputed 53-type domain or on the earlier exploratory partial-singleton routine.

## Wedge reversal and removal of an unsupported root

Write a wedge as $w=(L_x,y,z)$, viewing triangle $xyz$ at $x$ with ordered neighbors $y,z$. Reversal is $\overline w=(L_x,z,y)$. A retained edge glue identifies $w$ with $w'=(L_y,x,z)$.

An actual triangle supplies a third wedge $v=(L_z,x,y)$. It must be opposite $\overline w$, and its reversal must be opposite $\overline{w'}$. Thus the required condition is

$$
\mathrm{Opp}(\overline w)\cap
\overline{\mathrm{Opp}(\overline{w'})}\ne\varnothing.
$$

The independent implementation searches explicitly for this third-wedge witness, rather than reproducing the producer's bitset-flip operation. Reversal stays within the same link component because the corresponding two vertices are adjacent there. Every wedge of a glue must have support.

Removing a type when any one of its roots has no supported opposite is sound: all its root vertices correspond to actual neighbors of its center. Every actual edge has an opposite rooted component and every actual triangle has the third wedge above. Inductively, actual components and glues survive every necessary-condition pruning round. This is a universal requirement on the roots of a type; choosing a different isomorphism of that type cannot avoid it.

The independently reproduced map counts are

$$
151308\longrightarrow40239\longrightarrow9250\longrightarrow4232\longrightarrow3192.
$$

Exactly two types survive: `J?B@xzoyEo?` and ``J?bFF`wN?{?``. Both are four-regular, triangle-free graphs of order eleven. Their surviving map relation agrees exactly with the relation independently computed in the earlier, stronger workflow. The portable data bundle records these 3,192 glues and regenerates them from the simpler proof.

Edge irreducibility alone permits isolated vertices. The correct intermediate statement concerns **nonempty** link components. Every nonisolated vertex therefore has an eleven-vertex connected link of one of these two types, and degree eleven. Isolated vertices cause no gap in the final induction.

## Independent regeneration of the selected three-center sectors

At a vertex with the first link type, choose the adjacent link vertices $0,5$; for the second type choose $0,4$. Under any isomorphism with the actual link these give adjacent neighbors, hence a triangle of centers. It is sufficient to reduce every compatible model for these fixed choices.

Triangle-free links rule out a vertex adjacent to all three centers. Each central edge has the third center and three additional common vertices. The three pair-common groups are disjoint, and each center has three further neighbors adjacent only to it. Their neighborhood union therefore has exactly 21 vertices: three centers, three groups of three pair-common vertices, and three groups of three private vertices.

The independent generator fixes each chosen angle in both orientations. It enumerates every retained glue on the first two central edges and every compatible glue on the third edge that identifies the remaining triangle corner. It reconstructs all three link embeddings directly and checks their agreement. Sorting the otherwise unlabelled private groups only fixes names and loses no actual model up to relabeling.

This produces 617,984 glue combinations, 36,364 distinct labelled lower graphs, and 368 center-fixed colored isomorphism classes. The classes split independently into 24 for the first fixed-angle sector and 344 for the second. They exactly match the supplied positive family. The new colored-graph canonicalization individualizes and refines the six central-membership color classes; it does not import the producer's relative-side or orbit code. Each claimed isomorphism is also checked as an explicit equality of edge sets and fixes all three centers.

Every supplied representative and every transported labelled certificate is checked directly. The lower graph has 75 known edges. The packing uses only those edges, its triangles are edge-disjoint, every packed edge outside the three center stars is selected, and the actual cover budget is nonpositive. The cover meets all 55 triangles using the full three-center stars. Thus the result is stronger than merely checking the smaller marked set serialized with a witness.

## Ambient completeness and the final Tuza implication

Pairs of noncentral vertices sharing a center have their edge or nonedge fixed by that center's link. Exactly 54 remaining pairs share no center. They are the only unobserved edges within the 21-vertex union. Adding all of them creates no new triangle through a center; the independent replay adds them and checks coverage. The packing remains in the lower graph. Vertices outside the union are adjacent to no center, because the three centers already have degree eleven. They cannot create a triangle on a marked center spoke.

Consequently every actual ambient model admitted by the fixed-point conditions receives a valid nonempty Puleo edge reduction. This contradicts edge irreducibility whenever the graph has an edge.

Finally, the claimed class is closed under subgraphs. Degree and codegree bounds are monotone. If an edge has four common neighbors after deletions, it already had exactly those four before deletion, since the original codegree was at most four. Their independence is inherited. Therefore deleting the marked and selected edges stays in the class.

Induct on the number of edges. The edgeless case has $\tau=\nu=0$. A minimal counterexample has no edge reduction by Puleo's Lemma 4.3, but the checked classification and three-center witnesses give one at a nonisolated vertex. This contradiction proves the stated partial theorem. No connectedness assumption or missing isolated-vertex case is required.

## Reproducibility and verification limits

Run the command in the [README](README.md). The replay uses only its bundled graph and witness data, Python's standard library, a C++17 compiler and nauty `geng`; it reads no scratch-only research files. The complete recorded run took approximately 108 seconds. [verification.json](verification.json) records counts, versions, generator and source hashes.

This is an exact computer-assisted proof with independently checked paper bridges. Its graph-class generation trusts nauty, and neither the algorithms nor the complete mathematical statement have been checked in Lean or Rocq. The verdict applies to the precise hereditary subclass stated above, not to the original unrestricted conjecture.
