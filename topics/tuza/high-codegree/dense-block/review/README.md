# Independent audit of the dense twelve-vertex block

2026-12-02. **Pass: agent-assisted mathematical and computational review.**
This reviewer did not develop the proposed dense-block construction. The
review is independent of its producer implementation and uses a separate
standard-library checker. It is not a blind review, human peer review, or a
Lean/Rocq verification. Formal verification status: none.

## Exact claim reviewed

Let $U$ induce $K_{12}-F$ in a finite simple graph, where
$r=|E(F)|\leq5$. If at most $r+6$ edges leave $U$, then $U$ is reducible in
Puleo's sense. Consequently it is reducible under $\Delta(G)\leq11$.
The reviewed argument and witness data are in
[the investigator’s proof](../README.md) and
[certificates.json](../certificates.json).

The theorem holds as stated. It does not assume that the two nonmissing
endpoints exist, that the graph has maximum triangle codegree ten, or that
the exterior graph is sparse. No substantive mathematical objection was
found. It establishes a local reduction, not the full Tuza conjecture.

## Mathematical review

The cyclic triples on thirteen vertices were directly checked to form a
Steiner triple system. Deleting one vertex therefore leaves twenty
edge-disjoint triangles on twelve vertices with a perfect-matching leave.
A relabelling can send that leave to any perfect matching. If a target
triangle avoids the target matching, its three vertices lie in three
different matching pairs, so a pair-preserving bijection also sends a chosen
base triangle to it. This supplies exactly the prescribed-triangle freedom
used by the argument.

The four cases on a five-edge missing graph are exhaustive and valid:

- If it contains a triangle, one other missing edge can be put in the leave
  while prescribing that triangle. At most one further packed triangle is
  lost.
- If it is triangle-free with matching number at least three, three missing
  edges can be put in the leave, losing at most two packing triangles.
- If it is triangle-free with matching number two, among the three edges
  outside a chosen maximum matching, two share a vertex. Their closing edge
  is present. Thus their triangle has no edge in the prescribed matching,
  including its closing edge. Prescribing it absorbs two missing edges, and
  only one other missing edge can cost a second packed triangle.
- A triangle-free graph with matching number one is a star. Two packed
  triangles through a center use four different other vertices, and the
  center's leave partner is a fifth different vertex. Relabelling these
  to the five missing leaves puts all deletions into two packed triangles
  and the leave.

In the first and third cases, completing a partial matching while avoiding
a prescribed triangle is valid even when a triangle vertex is already
matched. No prescribed matching edge joins two triangle vertices. Pair each
still-unmatched triangle vertex with a distinct unused exterior vertex, then
pair the remaining exterior vertices. Twelve vertices provide ample room.
This point was checked explicitly because shared vertices are permitted and
should not be mistaken for a requirement of vertex-disjointness.

For fewer than five missing edges, extend the missing set arbitrarily to
five; a packing avoiding that extension also avoids the original missing
set. Hence every block in the theorem has at least eighteen triangles.

The balanced partition argument is also complete. A missing graph on twelve
vertices with at most five edges has at least two isolates, and no component
has more than six vertices. A largest component of sizes six, five or four
can be completed to six with isolates. If the largest size is three, use
two such components, or the unique such component with at least three
isolates. If all nontrivial components have size two, use three edges as one
part when possible and otherwise fill with isolates. Thus whole components
can always be assigned to two parts of six, so all missing edges are internal.

Selecting present within-part edges costs $30-r$ and meets every internal
triangle. Selecting every boundary edge meets every triangle meeting $U$
and leaving it, including a triangle with only one vertex in $U$. All packed
triangles lie in $U$, so no spent edge has both endpoints outside the marked
set. Under the stated boundary bound the total cost is at most $36$, within
the credit from eighteen triangles. For maximum degree eleven, the boundary
has at most $\sum_{x\in U}d_F(x)=2r$, giving total cost at most
$30+r\leq35$. The degree-eleven consequence is therefore strict.

## Independent exact computation

Run from the repository root:

```sh
python3 topics/tuza/high-codegree/dense-block/review/review.py
```

[review.py](review.py) imports no producer code, optimization solver, nauty,
or graph library. It freshly enumerates connected nontrivial missing-graph
components with at most five edges, canonicalizes them by exhaustive
permutations inside degree classes, and enumerates all component multisets
with total edge count at most five. Isolates fill the remaining twelve
vertices. This independent census has $1,1,2,5,11,26$ classes by edge count,
exactly forty-six. Every supplied witness belongs to a different class and
every independently regenerated class is covered. Since five edges have at
most ten nonisolated vertices, using the producer's ten-vertex representations
does not restrict the proposed twelve-vertex theorem.

For all forty-six records the checker expands the eighteen triangles,
checks every edge and pairwise disjointness, verifies the balanced partition,
checks all internal triangles against the selected set, and checks both
boundary formulas. The smallest degree-eleven slack is one. Input and checker
hashes, counts and the new path witness are recorded in [results.json](results.json).
The default command prints its report and writes no repository file. Add
`--output /path/to/results.json` to save a new report explicitly.

The mathematical case proof does not depend on the finite census, and the
independent census does not depend on nauty. The witness data remain an input;
the checker verifies their mathematical content rather than accepting the
producer's reported verdicts.

## Six missing path edges: exact scope of the obstruction

For $J=K_{12}-P_7$ there are sixty edges and ten odd-degree vertices. A triangle
packing has even degree at every vertex, so its leave has odd degree at those
ten vertices and at least five edges. Therefore $\nu(J)\leq18$.

The review additionally gives an explicit eighteen-triangle packing by a
separate fixed relabelling of the checked design. Three path edges enter the
leave, two enter the prescribed triangle $(3,4,5)$, and only one more packed
triangle is discarded. The expanded packing is checked and recorded. Thus
$\nu(J)=18$, strengthening the upper bound needed by the submitted argument.

A cover of only twenty-four edges would leave a triangle-free graph with
thirty-six edges. Mantel's equality case forces a complete $K_{6,6}$. Every
missing path edge would then have to be internal to a part, forcing all seven
path vertices into one six-vertex part, which is impossible. Thus every
triangle cover, including a non-bipartite-complement cover, has size at least
twenty-five. Conversely the five path isolates against its seven vertices
give a $K_{5,7}$ subgraph with thirty-five edges, proving $\tau(J)=25$.
The checker independently tests all $4096$ cuts and confirms that both the
maximum unrestricted and maximum balanced cut have size thirty-five. The
lower bound for *arbitrary* triangle covers comes from the paper Mantel
argument, not from merely enumerating cuts.

Consequently any method that adds all twelve boundary edges permitted by
the degree bound to an internal triangle cover spends at least $37$, while
an internal packing supplies at most $36$ credits. This is an exact barrier
to that charging rule. It does not prove that $U$ is irreducible. For example,
some boundary edges might lie in no triangle or admit a cheaper exterior
cover, as the investigator correctly states.

## Attribution and limits

The reduction framework is
[Puleo, Definition 2.1 and Lemma 2.2](https://doi.org/10.1016/j.ejc.2015.03.006).
[Kandasamy, arXiv:2610.15269v1, Lemma 4.8](https://arxiv.org/html/2610.15269v1#S4.SS3)
was compared with the new argument. It handles an eleven-vertex block at
maximum degree ten, with a seventeen-triangle design and four-cycle leave.
The new argument uses the twelve-vertex twenty-triangle design and its
perfect-matching leave; the missing-edge placement and boundary accounting
follow the existing approach. The review checks the stated local theorem and
method obstruction. It does not establish priority, recheck all of the
external degree-ten theorem, or provide a proof-assistant formalization.
