# Subcubic links at maximum degree eleven

**Replication of a previously reported case.** The finite computation and argument below are preserved as research history. Work on this case has stopped. The supplementary text `outputs/tuza_mad45_4_book3_proof.txt` explicitly states the bound $\mathrm{mad}(G)\le45/4$ at book number at most three and gives the same complete order-eleven census, including the subdivided bridge exception. The later density theorem gives $\mathrm{mad}(G)\le25/2$ in this case. Maximum degree eleven implies both density conditions, and with no four-triangle edges the additional overlap condition holds. We compared the statements and finite tables with the originals; independent checking of the broader external proofs is pending. [Kandasamy’s pinned verification archive](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Tsujimura, arXiv:2611.11128v2, Theorem 1.1 and §1.1](https://arxiv.org/html/2611.11128v2#S1)

## Statement and attribution

For every finite simple graph $G$ with maximum degree at most eleven and with every edge belonging to at most three triangles,

$$
\tau(G)\leq2\nu(G).
$$

This extends the subcubic-link part of [Kandasamy, arXiv:2610.15269v1, §3.1](https://arxiv.org/html/2610.15269v1#S3.SS1) by one vertex in a link. The reducibility framework is due to Puleo. The diamond triangle-count mechanism and the Petersen-pair strategy are Kandasamy's Lemmas 3.2 and 3.3. The contribution investigated here is the exact order-eleven classification and its compatibility with that mechanism. The Petersen certificate below was constructed independently as a prerequisite; it is not claimed as new mathematics.

## 1. Reducibility and WKE links

A nonempty vertex set $U$ is reducible when there are an edge-disjoint triangle packing $S$ and an edge set $X$ satisfying all three conditions:

1. $|X|\leq2|S|$;
2. no triangle of $G-X$ meets $U$;
3. every edge of $S$ with both endpoints outside $U$ belongs to $X$.

Set $G'=(G-X)-U$. A packing in $G'$ is edge-disjoint from $S$ by condition 3, and a cover of $G'$ together with $X$ covers $G$. Consequently Tuza's inequality for $G'$ implies it for $G$.

A graph $L$ is **weak König–Egerváry (WKE)** if a matching $M$ and a vertex set $Q$ satisfy $|Q|\leq|M|$ and $E(L-Q)\subseteq M$. Here $Q$ need not consist of matching endpoints.

Suppose a connected component $C$ of the link $G[N(v)]$ is WKE. For each $ab\in M$, take the triangle $vab$; they are edge-disjoint. Select the edges $M$ and the spokes $vq$ for $q\in Q$ as $X$, of size at most $2|M|$. Every triangle using a spoke from $v$ to $C$ is covered: its two other vertices both lie in $C$, and its link edge either meets $Q$ or belongs to $M$.

Delete from $G$ both $X$ and all spokes from $v$ to $C$. This removes at least one edge. Every packed edge has been deleted, and every triangle using a deleted spoke is covered by $X$. Thus a packing and cover in the smaller graph extend as above. This includes $M=Q=\varnothing$ for an isolated link component.

Choose a counterexample in the hereditary class from the statement minimizing $|V(G)|+|E(G)|$. An isolated vertex can be deleted. The preceding reductions show that no component of any link is WKE. All smaller graphs used in this argument retain both maximum-degree and edge-codegree bounds.

## 2. Exact finite classification

The program [link_census.py](code/link_census.py) enumerated every connected simple subcubic graph of each order from one through eleven, up to isomorphism, with `geng -cq -D3 n`. The counts were

| Order | Connected subcubic graphs | Non-WKE |
|---|---:|---:|
| 1 | 1 | 0 |
| 2 | 1 | 0 |
| 3 | 2 | 0 |
| 4 | 6 | 0 |
| 5 | 10 | 0 |
| 6 | 29 | 0 |
| 7 | 64 | 0 |
| 8 | 194 | 0 |
| 9 | 531 | 0 |
| 10 | 1733 | 2 |
| 11 | 5524 | 1 |

The three exceptions are:

- $P$, the Petersen graph, of order ten;
- $R$, of order ten, formed by subdividing one edge in each of two disjoint $K_4$ graphs and joining the two subdivision vertices by an edge;
- $R'$, of order eleven, obtained from $R$ by subdividing that joining edge once.

Their explicit edge sets and graph6 strings are in [link-census.json](results/link-census.json). Positive matching/set witnesses for every other graph are in [link-witnesses.jsonl](results/link-witnesses.jsonl).

**Completeness of the WKE test.** For each vertex set $Q$ of size at most the matching number of $L$, inspect $L-Q$. If it has a vertex of degree greater than one, its edges cannot lie in a matching. Otherwise its edge set is a forced matching $R_Q$. A matching containing $R_Q$ can have largest size

$$
|R_Q|+\nu_m(L-V(R_Q)),
$$

where $\nu_m$ is ordinary matching number. The program computes this number by exact subset recursion, considering both leaving a vertex unmatched and every possible edge incident with it. It accepts precisely when the displayed size is at least $|Q|$. These steps are necessary and sufficient for a WKE witness. No maximum-matching library or floating-point solver is used.

In $G$, every link is subcubic because an edge's triangle codegree equals the degree of its other endpoint in the link. A link has at most eleven vertices. Each non-WKE connected component must have order at least ten by the census, so a link cannot have two components. Therefore every link is $P$, $R$ or $R'$.

## 3. The new link has the same ambient obstruction

For an edge $pq$, let $k(pq)$ be the number of copies of $K_4$ containing it. For a vertex $p$, triangles containing a vertex $q$ of the link at $p$ correspond bijectively to copies of $K_4$ containing $pq$.

The Petersen graph has no triangles. In both $R$ and $R'$, each triangle has vertex triangle-count multiset $(2,2,1)$. To see this, in a subdivided $K_4$, the two triangles share the edge between its two diamond centers. Each center belongs to two triangles and each tip belongs to one. Joining the subdivision vertices, or subdividing their joining edge, adds no triangles.

Suppose a link at $x$ is $R$ or $R'$. Pick one diamond, with centers $a,b$ and nonadjacent tips $c,d$. Both centers have precisely the three neighbors given by this diamond in the link. Edge codegrees at most three imply

$$
N(x)\cap N(a)=\{b,c,d\},\qquad
N(x)\cap N(b)=\{a,c,d\},\qquad
N(a)\cap N(b)=\{x,c,d\}.
$$

Thus $k(xa)=k(xb)=k(ab)=2$. Tip $c$ has a third neighbor $z$ in the link, beyond $a,b$. Neither $a$ nor $b$ joins $z$, since their three link neighbors are already occupied. Hence the common neighbors of $x,c$ induce exactly the edge $ab$, and $k(xc)=1$.

In the link at $a$, triangle $xbc$ has triangle counts $2$ at $x$ and $2$ at $b$. Its link is one of $P,R,R'$, so this triangle's signature must be $(2,2,1)$; therefore $k(ac)=1$. The same argument in the link at $b$ gives $k(bc)=1$.

But now triangle $xab$ in the link at $c$ has counts

$$
(k(cx),k(ca),k(cb))=(1,1,1),
$$

which occurs in none of $P,R,R'$. This contradiction excludes both $R$ and $R'$. Every link is Petersen, so every vertex of $G$ has degree ten.

## 4. Explicit Petersen-pair reduction

Take an edge $uv$. Its three common neighbors are independent. Each endpoint has six additional private neighbors, and its link is Petersen. Realize Petersen as the graph on two-element subsets of a five-element set, adjacent when disjoint. The stabilizer of a chosen vertex induces all six permutations of its three neighbors. Consequently the two endpoint links can be labeled consistently on their common set; the only unspecified edges in their combined neighborhood join one private set to the other.

Use labels $u=0,v=1$, common neighbors $2,3,4$, private neighbors $5,\ldots,10$ at $u$ and $11,\ldots,16$ at $v$. The precise link labeling is generated in [petersen_pair.py](code/petersen_pair.py). Take the packing

$$
S=\{012,036,05(10),078,14(11),1(12)(16),1(13)(15)\}.
$$

Parentheses separate multi-digit vertex labels. The triangles' vertex lists are also stored without this notation in [petersen-pair.json](results/petersen-pair.json).

Take the following fourteen edges:

$$
X=\{02,04,06,09,12,13,1(11),1(14),36,4(11),5(10),78,(12)(16),(13)(15)\}.
$$

Direct exact substitution verifies that the seven triangles are edge-disjoint, that every spent edge outside $\{u,v\}$ belongs to $X$, and that $X$ meets all 27 triangles containing either endpoint. In particular $|X|=14=2|S|$.

Arbitrary edges between the private sets create no triangle at $u$ or $v$, so the certificate remains valid. Neither endpoint has an outside neighbor. No condition on triangles through the other fifteen vertices is required: we remove only $u,v$, and all packing edges remaining outside them are in $X$.

This is a reducible pair, contradicting minimality and proving the stated partial theorem subject to the finite classification.

## Scope

The graph consequence and the eleven-vertex classification both appear in the earlier supplementary text. Current work concerns the [codegree-four neighborhoods](next-step.md).
