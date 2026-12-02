# Independent four-edge linear-forest review

**Verdict: accepted.** The local reduction and the sharp seven-edge forcing
threshold have the following elementary proofs. The accompanying exact check
also determines the scope of certificates confined to the six-clique.
This is an independent, nonblind, agent-assisted review. **Lean/Rocq
verification: none.**

## Statement and ambient scope

Let G be any finite simple graph, and let K be a clique on six vertices.
Call a clique edge free if it has **no common neighbor anywhere outside K**.
If the free edges contain a four-edge linear forest, then G has a nonempty
packing–covering edge reduction. There is no degree or book-number hypothesis,
and no restriction on the exterior common neighbors of the other clique edges.

A linear forest is an acyclic graph of maximum degree at most two. The
four-edge subforest uses the six vertices of K, with isolated vertices allowed.
This is a spanning linear subgraph, not necessarily a maximal/componentwise
spanning forest. A connected free-edge graph would have a maximal spanning
forest with five edges, so “a spanning forest of four edges” without this
qualification is potentially misleading.

## One packing supplies all three certificates

Write ij for an edge and ijk for a triangle. A linear forest with four edges
on six vertices has two components, including isolated vertices. After
relabeling, its marked edge set F has one of these forms:

| Shape | F | Chords of its length-two paths |
|---|---|---|
| P5 and an isolated vertex | 01,12,23,34 | 02,13,24 |
| P4 and P2 | 01,12,23,45 | 02,13 |
| Two P3 components | 01,12,34,45 | 02,35 |

In all three cases use the same edge-disjoint triangle packing

$$
S=\{012,045,135,234\}.
$$

Its twelve edges are precisely those of K except the matching

$$
M=\{03,14,25\}.
$$

The table shows that F is contained in E(S), and M contains no chord of a
length-two path of F. Therefore F union M is triangle-free. Indeed, a triangle
cannot have two matching edges; with no matching edge it would be a cycle in
F; with one matching edge, that edge would be such a forbidden chord.

Select

$$
X=E(S)\setminus F=E(K)\setminus(F\cup M).
$$

Thus X meets every triangle inside K, has eight edges, and contains every
packed edge outside F. The packing has four triangles, so

$$
|X|=8=2|S|.
$$

Mark exactly the four edges of F. Every ambient triangle on a marked edge
lies inside K by exterior-freeness, and hence meets X. Arbitrary exterior
triangles on selected edges also meet X. Deleting F union X removes every
packed edge, so a packing of the residual graph extends by S and a transversal
extends by X. This is the asserted edge reduction. No assertion about exterior
triangles on unmarked, unselected edges is needed.

## Seven free edges force a suitable forest, and six do not

Every graph H on six vertices with at least seven edges contains a four-edge
linear subforest. Here is a direct proof. Its maximum degree d is at least
three, since maximum degree at most two would give at most six edges. Choose
a maximum-degree vertex v, and write J = H minus v.

If d=5, J has at least two edges. If they are disjoint, joining one end of
each through v gives a five-vertex path. If they are adjacent, extend that
three-vertex path through v to a fourth vertex of J, again obtaining a
five-vertex path.

Suppose d=4. If J has two disjoint edges, each has an end adjacent to v,
since J has only one nonneighbor of v. Joining these ends through v gives
a five-vertex path. Otherwise J's at least three edges are pairwise
intersecting, so they form a star or a triangle. For a triangle, order a
three-vertex path in it to end at a neighbor of v, then extend through v to
a neighbor outside that triangle. For a star whose center u is adjacent to
v, choose two leaves a,b adjacent to v and a fourth neighbor c of v distinct
from u,a,b. The path b,u,a,v,c has four edges. If u is not adjacent to v,
choose three star leaves a,b,c; the path a,u,b,v,c works.

Finally suppose d=3. Now J has at least four edges. If it has no matching of
size two, those edges form a star of size at least four, contrary to the
maximum degree bound. Take two disjoint edges of J. If both have an end
adjacent to v, join those ends through v to obtain a five-vertex path.
Otherwise one edge joins the two nonneighbors of v, and the other lies
between two of its three neighbors. Use the latter edge, v, and its third
neighbor to form a four-vertex path; the former edge is a disjoint P2.
This also gives a four-edge linear forest.

The elementary fact used here is that pairwise-intersecting graph edges form
a star or, if there is no common endpoint, a triangle. All cases are exhausted.

The threshold is sharp: K4 together with two isolated vertices has six edges
but no acyclic four-edge subgraph, since every nontrivial edge lies on just
four vertices. Consequently at least seven free clique edges guarantee the
reduction above.

## Exact finite scope of clique-confined certificates

The positive forest result is universal in the stated ambient sense. The
following converse has a narrower, explicitly computational scope: a declared
set U of free edges in K admits a reduction with packing and selected edges
entirely inside K, and nonempty marked set contained in U, **if and only if**
U contains one of the four-edge linear forests above.

For clarity, this is not a necessary condition for an arbitrary reduction of
the ambient graph. Outside vertices or other marked edges may supply further
reductions. Failure of this clique-confined certificate family does not assert
an ambient obstruction or a counterexample to Tuza.

Here is the complete criterion checked by the independent program. For a
selected set X inside K, let B(X) be the unselected clique edges every triangle
on which meets X. A clique-confined certificate with marks contained in U
exists exactly when, for some X,

$$
\nu\bigl(X\cup(U\cap B(X))\bigr)\ge\left\lceil |X|/2\right\rceil>0.
$$

For necessity, normalize the marked set to E(S) minus X. It is nonempty
because 3|S| is greater than |X|, and it lies in U intersect B(X). For
sufficiency, take a packing attaining the displayed bound and mark its
unselected edges. They are nonempty, lie in U, and all their triangles meet
X. Maximum clique packing size is four, so it suffices to test selected
sets of at most eight edges. The program computes each packing number by
an exact triangle-deletion recurrence.

The standalone [checker](check.py) verifies the common packing and all 630
labeled four-edge linear forests, then all 32,768 declared free-edge sets.
Exactly 30,986 have such a certificate. The other 1,782 have at most six edges;
their twenty-one isomorphism classes all fail the displayed criterion. These
negative cases agree exactly with the submitted `free-hard.txt`, but that
file is not an input needed for the standalone result. The six-edge K4
example also shows sharpness within this clique-confined family. This still
does not make seven a claimed sharp threshold for unrestricted ambient
reducibility.

From the repository root, with Python 3.10 or later:

```sh
python3 topics/tuza/high-codegree/six-clique-incidence/review-forest/check.py
```

The replay uses only the standard library and writes nothing by default.
Add `--output /path/to/result.json` to record a run. The optional
`--compare-producer /path/to/free-hard.txt` checks equality to that submitted
list. The checked counts, certificates and source hash are in
[results.json](results.json). The paper proof supplies the ambient argument;
the finite checker is not a Lean or Rocq formalization of it.
