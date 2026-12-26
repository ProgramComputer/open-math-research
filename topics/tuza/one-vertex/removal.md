# No classified graph after three edge deletions

Proposed continuation of [the exceptional graph reduction](bipartite-core.md), 26 December 2026. Let $W$ be a smallest exceptional graph by edge count. It consists of one triangle component and satisfies the hypotheses of [the exposure restriction](exposure.md) and [the small link component theorem](small-components.md).

**Theorem 1.** Deleting any set of at most three edges of $W$ leaves an unclassified graph.

For comparison, [Shi's deletion theorem](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2674-L2741) concerns a first failure of the joint assertion. The starting graph here already has deficit one. The proof uses the extra cover cost of all three edges to force tips outside the units and then tests the five possible deletion graphs.

**Proof.** Put $h=\nu(W)$. Suppose $F=W-D$ is classified with $|D|\le3$. Then

$$
2h-1-|D|\le\tau(F)=2\nu(F)=2r(F)\le2r(W)\le2h-4.
$$

Thus $|D|=3$, $\nu(F)=h-2$ and all three deletions cost one cover edge apiece. Also $h\ge3$, since $h=2$ would force a four-clique-free graph and hence a five-wheel by [the packing-number-two lemma](near-elimination.md). In particular $F$ has a unit.

Write $S$ for the endpoints of $D$. We record four facts.

1. Each edge $e=ij$ of $D$ has a free tip. This means a vertex $p$ with both $ip,jp$ in $F$ and on no triangle there. Indeed an isolated unit of $F$ misses an endpoint and sees at most one edge over all the two-edge paths between $i,j$ in $F$. Otherwise two neighbors of the missing endpoint in that unit would put it there as well. If every path met a unit, choose minimum unit covers meeting all of them and pay the other two edges of $D$. This would save a payment. A free tip cannot belong to any unit containing an endpoint of $e$.
2. Every vertex outside $S$ lies in at least one unit of $F$. Otherwise its link in $W$ consists only of edges in $D$. A connected graph on at least five vertices needs at least four edges, contrary to the small link component theorem.
3. For every unit $U$ the set $P=S\cap V(U)$ is independent in the deletion graph $(S,D)$ and has at least two vertices. Indeed all exposed edges must touch $P$. For a four-clique they cannot all touch one vertex. For a five-clique with $P$ a singleton, each vertex outside $U$ sees at most one vertex of $U$ in $F$. Hence all exposures in $W$ are edges through the singleton, at most one per deletion. Some vertex of $U$ is incident with none of these at most three edges. Its link would have a complete component of order four, impossible.
4. Each unit has at least three exposures. A deleted edge with one endpoint in the unit can give at most one exposure through a triangle on that edge alone among the deletions. Additional exposures are possible only if two edges of $D$ from a common outside vertex go into the unit.


### Five possible deletion graphs

**Triangle.** Its independence number is one, contrary to fact 3.

**Three-edge star.** Every unit contains at least two of the three leaves. Thus any two units already share a leaf, so a vertex outside $S$ belongs to just one unit. Let a unit $U$ have order $q$ and put $p=|P|$. Each of its $q-p$ vertices outside $S$ has degree at least five and needs at least $6-q$ more neighbors off the unit. These neighbors can only be in $S-P$, since edges with neither end in $S$ keep all their triangles. Each vertex of $S-P$ can serve at most one of these needs by the outside-neighbor rule in $F$. But

$$
(q-p)(6-q)>4-p
$$

for $q\in\lbrace4,5\rbrace$ and $p\in\lbrace2,3\rbrace$.

**Three-edge path $a,b,c,d$.** Every unit contains $b$ or $c$. Otherwise $P=\lbrace a,d\rbrace$ and at most two exposures are possible since no outside vertex has deleted edges to both. Thus by facts 1 and 2 a free tip for $bc$ lies in $S$. But neither $a$ nor $d$ is adjacent to both in $F$.

**Two-edge path $a,x,b$ and disjoint edge $cd$.** Every unit contains $a$ or $x$. Otherwise $P$ consists of $b$ and one endpoint of $cd$, with at most two exposures. Hence a free tip of $ax$ belongs to $S$ and is in no unit. It cannot be $b$ since $xb$ is missing, so say it is $c$. The only possible projections $P$ now are

$$
\lbrace a,b\rbrace,\quad \lbrace a,b,d\rbrace,\quad \lbrace x,d\rbrace .
$$

Indeed a projection using $x$ cannot contain $a,b$. A projection missing $x$ must contain both $a,b$ since otherwise only two exposures are possible. No pair of vertices can occur together in two projections, so there are at most two units. With one unit the vertex $c$ has at most one neighbor in it and at most two further old neighbors in $S$ outside the unit, giving degree at most four including $cd$. With two units their projections cover $S-\lbrace c\rbrace$. Now $c$ has at most two old neighbors in all, again impossible.

**Matching of size three.** Every unit contains an endpoint from each deleted edge by fact 4. All free tips therefore belong to $S$ and to no unit. At least two different vertices are required since no endpoint can be a tip for its own edge. Each unit uses exactly one endpoint from each deleted edge, so two endpoints of different deleted edges are missing from all units. Every unit then contains their two respective partners. Consequently there is just one unit. Any free tip has at most one old neighbor there and at most two other old neighbors among the remaining vertices of $S$. One further deleted edge gives degree at most four.

These contradictions prove Theorem 1. $\square$
