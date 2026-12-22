# Tuza’s inequality for maximum degree eleven and book number four

Let $G$ be a finite simple graph of maximum degree at most eleven. If every edge belongs to at most four triangles, then

$$
\tau(G)\le 2\nu(G),
$$

where $\tau$ is the minimum number of edges meeting every triangle and $\nu$ is the maximum number of edge-disjoint triangles. The second hypothesis bounds the **book number** of $G$. Tuza asks for the same inequality on all finite simple graphs. The proof below establishes a partial theorem toward that conjecture. Formal verification is **⬜ None**. No Lean or Rocq proof is claimed.

[Standalone manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Theorem 1 states the result. Sections 2–4 prove the local reductions, including the seven prerequisite arguments. Sections 5–6 compare the links around each triangle and check the final three-center and four-center certificates. Section 7 gives separate replay commands for the prerequisite and main computations.

[Tuza’s original question, 1990, abstract on p. 373](https://link.springer.com/article/10.1007/BF01787705#Abs1) · [Source and scope checks](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/eligibility.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

## Build the manuscript

Use Tectonic 0.17.0 with its LaTeX bundle. From the repository root, run

```sh
cd topics/tuza/book-four-eleven
SOURCE_DATE_EPOCH=1797897600 tectonic paper.tex
```

The build produces `paper.pdf` in this folder. The mathematical checks below run separately from the typesetting step.

## An edge-minimal counterexample

Both degree bounds persist under edge and vertex deletion. Choose a counterexample with the fewest edges and discard isolated vertices. Suppose there are a nonempty set $F$ of marked edges, an edge-disjoint triangle packing $S$, and selected edges $X$ that meet every triangle touching $F$, contain every edge of $S$ outside $F$, and satisfy $|X|\le2|S|$. Delete $F\cup X$. A packing of the smaller graph extends by $S$ and a transversal extends by $X$, contradicting minimality. Every edge is therefore in at least two triangles. An unused edge can be deleted. For an edge in just one triangle, mark that edge, pack the triangle and select its other two edges. This reduction is the local packing–transversal method of Puleo. [Reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006)

For each edge $uv$ in four triangles, its four common neighbors induce a matching by the earlier reductions under these same degree bounds. Thus they span zero, one or two disjoint edges. If all such neighborhoods are independent, the independently reviewed [independent-common-neighbor theorem](../independent-codegree-four/README.md) already gives the conclusion. Assume at least one is nonempty. [Matching reduction and prerequisites](prerequisites.md)

## Which endpoint links can contain a triangle?

In the link $G[N(u)]$, the degree of a vertex $v$ is the number of triangles on $uv$. Every connected component of the link consequently has order from three to eleven and all degrees from two to four. The neighborhood of every degree-four root induces a matching. Adjacent link vertices cannot have three or more common neighbors in the link. With exactly three, their ambient four-common-neighbor graph contains a three-leaf star centered at $u$. With more, their ambient edge exceeds the book bound.

1. Generate all 404,515 possible connected component types before these restrictions. Apply the two preceding tests and the single-center reductions. For the latter, take an edge-disjoint packing $A$ inside the component, a matching $M$ among the remaining edges and a vertex set $Q$ meeting all remaining edges outside $M$. If $|A|+|Q|\le |M|$, mark every spoke into the component. Pack $A$ and the triangles from $u$ on $M$. Select the edges of $A$ and $M$ together with spokes to $Q$. Exactly 1,113 types remain, all of order at least nine. Every nonisolated vertex now has a single link component, since its degree is at most eleven.
2. For a root whose four common neighbors span two disjoint edges, test each opposite rooted link under every isomorphism of the common graph. The six-vertex core consists of the two centers and the four common neighbors. Enumerate its packings and covers, requiring every spent common rim edge to be selected. On each side, the edges outside that core have at least one private end. Pack triangles there and triangles on a matching joined to the endpoint. Select the edges of those side triangles and the matching, together with private spokes, using the core’s selected spokes to finish the cover. Require the matching to avoid the core’s spent spokes. The side packings use disjoint edges. On each side, select enough private spokes that every residual side edge meets one of their private ends or a common end whose spoke the core selected. The combined selection then meets every triangle on the two marked stars. The core and two side costs add as $|X|-2|S|$. A map with a nonpositive sum is impossible in the counterexample. All actual maps are among those left by this test. [Endpoint construction and exact replay](incidence/README.md)
3. Remove a type when any required root has no possible opposite endpoint. At two-edge roots, only 28 of 1,505,528 tested identifications initially survive. The root requirement leaves 751 types. Repeating for one-edge roots gives 7,177 surviving identifications out of 21,248,680 tested. Requiring support at both kinds of roots leaves 93 types and 636 labelled one-edge maps. No two-edge root remains.
4. Around each triangle $uvw$, the map across $uv$ fixes the identity of its common vertex $w$. The maps across $uw$ and $vw$ must be compatible with the two orders of the same adjacent pair in the link at $w$. The [three-corner condition](../independent-codegree-four/README.md#agreement-at-a-third-vertex) therefore removes maps that cannot occur. The producer also excludes positive spoke reductions at independent interfaces and repeats the root-support check. Its fixed point has 45 types and 59,548 maps. A separately written, more permissive test leaves 77 types. In both lists precisely the following three types contain any triangle. The second computation alone suffices for this conclusion. [Independent incidence and triangle review](review-incidence/README.md)

| Triangle-containing link in graph6 | Order | Unordered triangles |
|---|---:|---:|
| `HCrfbo{` | 9 | 3 |
| `J?BF@w{u@s?` | 11 | 1 |
| `J?Bcv@[MVC?` | 11 | 3 |

## The four-center reduction

Choose a four-common edge with nonempty common neighborhood graph. Its endpoints and the two ends of the unique common edge form a clique $K$ of order four. For every $u\in K$, the other three clique vertices form a triangle in its link. Inspecting all seven triangles in the three links in the table shows that each of their vertices has link degree four, and its four neighbors have just one edge. Hence every edge of $K$ has exactly four common neighbors, among which the other two clique vertices supply that unique edge.

No exterior vertex can see three clique vertices. For the edge joining two of them it would meet the third within the common-neighbor graph, which already contains the edge on the other two clique vertices. Consequently each of the six clique edges has two exclusive exterior tips. At a clique vertex the link consists of the other three centers, its six tips and zero or two private vertices. This follows from the full link orders nine and eleven.

Choose any ordering of the four centers and of each pair of tips. By enumerating every ordered triangle in each possible center link, we obtain 17 possible labelled sites, up to permutation of private vertices. The $17^4=83{,}521$ ordered assignments contain every genuine configuration. Permuting centers and swapping tips consistently at the two incident sites gives 188 orbits. In every orbit an explicit packing and cover mark all four center stars and meet the reduction inequalities. The final check also permits every unseen edge compatible with those stars. Every triangle touching a marked edge has a center vertex, so knowing its full neighborhood suffices in the ambient graph. This contradicts minimality. [Four-center argument and witnesses](four-centers/README.md) · [Independent four-center review](review-four-centers/README.md)

## Verification and scope

The [replay driver](verify.py) runs the independent-common-neighbor theorem's producer checks, reconstructs the 93-type incidence boundary from nauty generation, computes the three triangle-containing survivors, and replays all four-center certificates. Use Python 3.10 or later, a C++20 compiler and nauty `geng`. The state elimination, orbits and certificates use exact integer arithmetic. The earlier reductions and their separate verification packages are linked above. [Topic verification record](../verification.json)

```sh
python3 topics/tuza/book-four-eleven/verify.py --geng /absolute/path/to/geng
```

The replay checks 368 three-center certificates. Expect 93 types after the two incidence stages, 45 after triangle consistency, and 188 four-center certificates covering all 83,521 ordered assignments. The [separate incidence check](review-incidence/README.md) leaves 77 types and gives the same three triangle-containing links. The [prerequisite index](prerequisites.md) links the earlier checks at their pinned research revision. The main driver assumes those reductions.

Kandasamy treats maximum degree ten and gives a supplementary density result at book number three. Tsujimura treats a broader density range at book number three and restricted overlap at book number four. Here there is no restriction on the subgraph formed by the four-triangle edges. The proof leaves degree-eleven graphs with book number at least five outside its scope. [Kandasamy’s degree-ten theorem](https://arxiv.org/html/2610.15269v1#S3.SS3) · [Pinned supplement](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Tsujimura, Theorem 1.1](https://arxiv.org/html/2611.11128v2#S1)

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/tuza/book-four-eleven/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
