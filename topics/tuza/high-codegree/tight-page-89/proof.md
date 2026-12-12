# One forbidden saturated page at a tight edge

Let $G$ be an edge-minimal counterexample to Tuza's triangle packing–covering conjecture with maximum degree at most eleven and book number at most five. Suppose $xy$ belongs to six four-cliques. By the tight-edge matching and endpoint-degree theorems, $x,y$ have degree eleven, their common neighbors induce $K_{3,2}$, and neither endpoint is incident to a second such edge. Write $D$ for the independent part of size three. Fix a common neighbor $z$ in the part of size two.

**Claim.** The following configuration cannot occur. Each endpoint has exactly one neighbor outside the central seven that is adjacent to $z$. Call these two neighbors $p$ on the $x$ side and $q$ on the $y$ side. The two sets $D\cap N(p)$ and $D\cap N(q)$ partition $D$ into parts of sizes one and two.

This is family 89 in the zero-based signature ordering of the tight-page expansion. The argument below treats every endpoint pair and both possibilities for $pq$. No Lean or Rocq proof is claimed.

## Two-center reductions

A certificate gives an edge-disjoint triangle packing $P$ and a set $X$ of selected edges. Suppose every triangle containing an edge used by $P$ outside $X$ meets $X$, and $|X|\le 2|P|$. Delete the packed edges and $X$, apply minimality, and add $P$ to the residual packing and $X$ to the residual cover. This rules out the configuration if $P$ is nonempty.

Use the 100,119 sorted two-center pairs produced by the existing tight-edge matching catalogue. Degree eleven and the stated geometry select 4,176 pairs. Six violate the matching theorem at an endpoint. Of the 4,170 others, 4,142 have literal certificates using only edges incident to $x$ or $y$ as unselected packed edges. Four of these certificates are copied from the earlier four-clique diamond result. All triangles on such edges are determined by the two complete links. The checker reconstructs both links and checks the packing, budget and coverage.

## Three-center reductions

For each of the remaining 28 pairs, fix one qualifying $z$. Its neighbors among the 17 vertices of the endpoint pair are $x,y$, the three vertices of $D$, and $p,q$. The only undetermined edge among these seven is $pq$. Fix its presence or absence. Every additional neighbor of $z$ lies outside both endpoint stars, so it cannot be adjacent to $x$ or $y$. It can meet five old anchors, namely $D\cup\lbrace p,q\rbrace$, and there are at most four such additional neighbors.

The certificate supplies several possible packings $P$ and edge selections $X$ on the old vertices. Each packing has positive size, each used edge away from $x,y,z$ belongs to $X$, and $X$ covers every known triangle through these centers. For each old witness, let $B$ be the anchors whose spoke to $z$ is used by $P$, $F$ the anchors whose spoke belongs to $X$, and $d=|X|-2|P|$. The checker reconstructs these quantities.

Regard the extra vertices as fresh neighbors and take the graph of all new edges of the link of $z$. Each new edge has a fresh end. Choose a set $Q$ of fresh vertices and a matching $M$ of new edges avoiding anchors in $B$. Impose the following two requirements.

- Every new edge with neither endpoint in $F\cup Q$ belongs to $M$.
- $|M|\ge d+|Q|$.

Pack the triangles formed by adding $z$ to each edge of $M$, select the edges of $M$, and select the spokes from $z$ to $Q$. The enlarged packing is edge-disjoint because the only potentially reused old spokes go to $B$. The assumptions ensure that all triangles through $z$ are hit and all unselected packed edges are incident to a center. The final deficit is $d+|Q|-|M|\le0$. Unknown edges elsewhere cannot change this conclusion, since every unselected packed edge is incident to $x,y$ or $z$ and their three links are now complete.

The checker enumerates all $Q$. For fixed $Q$ the first condition prescribes a mandatory set of edges. It tests that this set forms a matching avoiding $B$, then computes the maximum matching on the remaining available vertices by the ordinary deletion recurrence. This tests the two conditions exactly.

Represent a completion by four slots sorted by their five-bit anchor masks and the six possible edges among slots. The enumeration includes every completion up to a relabeling of the fresh vertices. Empty slots can represent absent vertices. Every edge in an edge-minimal counterexample has at least two triangles. Indeed, an edge in zero triangles can be deleted, and an edge in exactly one triangle permits packing that triangle and selecting its two other edges. Thus present fresh vertices have link degree from two through five, and so do the old anchors after completion. Completions failing every witness are also tested for an edge with at least six known triangles, which rules them out by the book bound.

## Verification

The 1,152 old witnesses cover all 56 third-center cases. The primary replay checks 13,712,020 padded encodings and the independent checker tests 13,670,020 encodings using only actual new neighbors. In each count, twelve extensions force an edge in six triangles and every other extension has a packing and cover reduction. [Commands and both run records](verification.md) · [Independent review](review/README.md)
