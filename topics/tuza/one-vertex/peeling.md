# Deleting an edge by inspecting two links

For a finite simple graph, let $\nu$ be the largest number of edge-disjoint triangles and $\tau$ the smallest number of edges meeting every triangle. We use [Ruilin Shi's joint assertion](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L135-L170). This asks for $\tau\le 2\nu$, with equality only if every triangle component is a four-clique or a five-clique. Triangles in a component are connected by steps across shared edges.

The [simultaneous matching theorem](simultaneous.md) is local. Its conclusion about the union has a useful extra property. Bipartiteness persists under taking subgraphs, so we can turn a restriction on a smallest failure into a test on the original graph.

## 1. A polynomial-time sufficient condition

For a current edge $xz$, take the two induced graphs

$$
L=G[N(x)\setminus\lbrace z\rbrace],
\qquad H=G[N(z)\setminus\lbrace x\rbrace].
$$

The union uses just the edges of these graphs. It includes no additional edges between the two exclusive neighborhoods. Delete $xz$ if $L\cup H$ is bipartite. Isolated vertices have no effect.

**Theorem 1.** If iterating this rule removes all triangles, every subgraph of the input satisfies the joint assertion. The order of deletion is immaterial. One may also interleave the [group rule](joint-local.md#1-marking-at-equality).

**Proof.** Suppose some subgraph fails, and take a failing subgraph $F$ minimal under inclusion. If an edge of $F$ passed the test in the current graph containing $F$, its reduced link union in $F$ would be bipartite too. This contradicts [Corollary 2](simultaneous.md). Thus $F$ survives every edge deletion.

For the group rule, temporarily omit the allowed exceptional vertex, if any. A nonempty deletable group consists of vertices with bipartite links after this omission, and no triangle there has exactly one member in the group. Both conditions pass to the intersection with $F$. If the exceptional vertex is absent in $F$, we use the version with no exception. A nonempty intersection would contradict the [marking theorem at equality](joint-local.md). With no exception the same contradiction follows by omitting any vertex outside the intersection. If the whole of $F$ is in the group, omit one vertex of $F$. Every remaining link is bipartite and no vertex is marked, again impossible. Thus this rule also preserves $F$. A failing graph must have a triangle, so the stated termination is impossible.

In fact if a sequence succeeds, it restricts to any subgraph by skipping absent edges and taking the surviving parts of the groups. In particular after any legal first move success is still possible. Each move removes at least one edge or vertex. For the edge rule try all edges and two-color each union. For groups try every possible exception and no exception, using the complement of the closed marked set as the largest possible group. These are polynomial-time tests. $\square$

## 2. An infinite family separating the tests

The comparison argument can work even when the marking and matching tests on individual links give no place to start. We give an example with just one triangle component. This is a separation of sufficient tests. It makes no claim of priority for the inequality on this family.

**Proposition 2.** Let $m\ge2$ and $m<r<2m$ be integers. Take two independent sets $A,B$ of size $r$ and a set $W$ of $2m$ vertices inducing a perfect matching. Include all edges between distinct sets. Then the following statements hold.

1. Every graph in this family passes Theorem 1, and $\tau<2\nu$.
2. The group rule alone has no legal first move.
3. Every link satisfies [Shi's necessary endpoint condition, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269). For each nonempty matching $M$ in the link, covering the edges outside $M$ touching its endpoints requires more than $|M|$ vertices.

**Proof.** For each matching edge of $W$, the two reduced links coincide with the complete bipartite graph on $A,B$. Delete all these edges. The complete tripartite graph left over passes the edge rule everywhere. For an edge between two classes, the union is bipartite between the third class and the other two. Triangles with one vertex in each class form one triangle component by changing one vertex at a time. Every other triangle shares an edge with such a triangle. This component has more than five vertices, so equality is excluded.

Without an exception every link contains a triangle. If one vertex of $A$ or $B$ is omitted, this remains true. If one vertex of $W$ is omitted, only its mate has a bipartite link. That mate lies on a triangle with two vertices in $A\cup B$, both initially marked. Hence the marking procedure always marks every remaining vertex.

For the last statement write $s=|M|>0$ and let $C$ cover the specified edges. There are two types of link.

**At a vertex of $W$.** The link is a complete bipartite graph on $A,B$ with an additional universal vertex $w$. If $w$ is missed by $C$ and matched by $M$, the $2r-1$ remaining edges from $w$ force that many vertices into $C$. This exceeds $s\le r$. If $w$ is missed by both, all $2s$ endpoints are required. So suppose $w\in C$. The bipartite edges that must be covered include a matching of size $s$. Indeed if $w$ is unmatched, take the two $s$-sets of matched vertices. If $w$ is matched, use all $s$ matched vertices on the side containing its partner and complete the other side to $s$ vertices arbitrarily. Every edge between these sets touches a matched vertex. Removing the matching edges leaves a perfect matching for $s\ge2$, by extending the deleted edges inside the two sets to a bijection and cyclically shifting its images. When $s=1$ use any remaining bipartite edge touching a matched vertex. Thus $|C|\ge1+s$.

**At a vertex of $A$ or $B$.** The link consists of an independent set $I$ of size $r$ joined to the $m$ disjoint pairs of $W$. Write $a$ for the number of matching edges from $I$ to $W$ and $b$ for the number inside $W$. Then $s=a+b$, $a+2b\le2m$ and $s\le2m-1$.

Suppose $|C|\le s$. If a matched vertex of $I$ is absent from $C$, all but its partner in $W$ are required. This forces $s=2m-1$ and $C$ to consist of those $2m-1$ vertices. At most one matched vertex of $I$ can then exist, since its partner is determined. But $a\le1$ gives $s\le m$, impossible. Hence $C$ contains all matched vertices of $I$.

Some matched vertex of $W$ is absent from $C$, or all $2s$ endpoints would be present. Thus $I\subseteq C$. Indeed every vertex of $I$ except possibly its partner is required, and that partner, if in $I$, is already covered. Each pair in $W$ touched by one of the $a$ cross edges needs a vertex of $C$, since that pair cannot be in $M$. Thus

$$
|C|\ge r+\lceil a/2\rceil> m+a/2\ge a+b,
$$

a contradiction. $\square$

For example $m=2,r=3$ gives ten vertices. The two disjoint pairs lie above a common $K_{3,3}$. The one-center endpoint condition holds even though the two-center rule immediately removes both pairs.

## 3. One extra deletion

**Corollary 3.** If deleting one edge or the three edges of one triangle makes the process of Theorem 1 succeed, the original graph satisfies $\tau\le2\nu$.

**Proof.** The process excludes a five-clique. At the first edge deletion inside it the two reduced links would contain the triangle on the other three vertices. At the first group deletion meeting it every deleted clique vertex would have a triangle in its link even after the one permitted omission. Thus the graph after the extra deletion either has a strict saving in Theorem 1 or has only four-cliques as triangle components. These are precisely the two cases of the [restoration argument](equality.md#6-the-extra-deletion), which needs no further assumption on the links. $\square$

## 4. Small checks

With Python 3.9 or later, run `python3 -B check_peeling.py` in this directory. The script checks the triangle component, all choices of marking exception, and one complete edge deletion sequence. It enumerates every nonempty matching in one representative of each of the two link types and computes the minimum endpoint cover by branching on an uncovered edge.

| $m$ | $r$ | Triangles | Matchings at a vertex of $W$ | Matchings at a vertex of $A$ | Edge deletions |
| --- | --- | --- | --- | --- | --- |
| 2 | 3 | 48 | 111 | 99 | 35 |
| 3 | 4 | 120 | 792 | 1735 | 67 |
| 3 | 5 | 180 | 6555 | 5647 | 88 |

The tests illustrate the separation. The proof for the infinite family is independent of the enumeration.
