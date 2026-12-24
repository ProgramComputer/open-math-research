# Adding a matching to a diamond-free graph

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Reviewed partial theorem.** The [independent agent-assisted blind review](blind-review.md) covers the matching theorem and its extension to bounded page incidences. Lean and Rocq coverage is ⬜ None. No priority claim.

**Statement.** Let $G$ be a finite simple graph. Suppose $M$ is a matching in $G$ and $H=G-M$ has no induced copy of $K_4$ minus one edge. Then $\tau(G)\le 2\nu(G)$. Here $\tau$ is the least number of edges meeting all triangles and $\nu$ is the largest number of pairwise edge-disjoint triangles. There is no bound on the matching, degree, clique order or number of triangles on an edge.

The result allows simultaneous restoration of arbitrarily many disjoint pairs, including when the endpoints lie in different overlapping cliques. A key difficulty is that a maximum packing in an old four-clique can fail to coexist with two new triangles using opposite edges. The proof records the two opposite pairs as separate resources whose joint cost can be paid from a clique cover.

## Integer models

Give the edge $ij$ the binary vector $e_i+e_j$ of its endpoints. Three distinct columns sum to zero exactly when their support forms a graph triangle. Indeed the subgraph of three edges must have all degrees even. The corresponding triples form a partial Steiner triple system on the edges, since two edges determine at most one triangle. Its transversal and matching numbers are precisely $\tau$ and $\nu$. The binary perspective is classical, see [Nomoto and van der Pol](https://doi.org/10.1137/22M1511229). We use additional restrictions that come from the graph.

Every edge in $H$ is in exactly one maximal clique, since all common neighbors of its endpoints are pairwise adjacent. Distinct maximal cliques therefore meet in at most one vertex. Every vertex outside such a clique has at most one neighbor inside it. Call the maximal cliques of order at least two blocks.

A triangle outside $H$ has one base $uv\in M$ and two old spokes $ux,vx$ for a tip $x$. Call it a page. Its spokes belong to different blocks because $uv$ is absent in $H$. In a block of order $n$, direct each page incidence along its spoke from the base endpoint to the tip. At most one arrow starts at each vertex, since its mate is unique and has at most one neighbor in the block. Thus there are at most $n$ incidences, and at most two per old edge. Call an edge active if it carries an incidence.

The proof gives a more general sufficient condition. Allow any $M$ with at most one edge in each $G$-triangle, provided $H$ is still diamond-free, each old edge has at most two page incidences and each block $B$ has at most $|V(B)|$ incidences. From this point on, only these assumptions are used. Even in this generality a fixed base sends at most one page into any given block. Only one endpoint of the base can lie there, and its other endpoint has at most one neighbor there.

An example for the matching version starts with the rook graph on an even $n$ by $n$ board for $n\ge4$. Two squares are adjacent if they share a row or column. The maximal cliques are the rows and columns, and every edge lies in just one. Tile the board by $2$ by $2$ subsquares and insert both diagonals in every tile. This is a perfect matching of nonedges. Every inserted edge has two pages and every old edge already lies in $n-2$ triangles. The triangle family is connected by edge sharing. Within a row or column one can change one member of a three-set at a time. The pages in every tile connect its two row cliques and its two column cliques.

For completeness the exact integer decomposition is as follows. For a packing $P$ of pages let $S_B(P)$ be the spokes used in block $B$. For a set $C$ of old edges let $b(C)$ count distinct bases having some page with neither spoke in $C$. Then

$$
\nu(G)=\max_P\left(|P|+\sum_B\nu(B-S_B(P))\right),\qquad
\tau(G)=\min_C\left(|C|+b(C)\right),
$$

where $C$ must cover all old triangles. Once the pages of a packing are fixed, the remaining packing choices are independent in the blocks. Once the old edges of a cover are fixed, exactly the counted bases are mandatory. These formulas preserve both optima. Below we construct bounds by restricting the choices. We do not assert equality of the optima after that restriction.

## Local choices in the blocks

For each block choose a number $p_B$ of old triangles to pack and a budget $2p_B$ for a cover. Use the initial active sets for all these choices. Only after making them in every block, erase the pages hit by fixed cover purchases. Erasure can only reduce the spokes that an old packing must avoid. The following rules leave an auxiliary triple system of surviving pages, possibly with some old triangles retained. Each page has its base and its two spoke resources, usually the actual spokes.

* For order two use $p_B=0$ and retain the actual edge.
* For order three with at most two active edges use $p_B=1$, take the triangle and buy all active edges, adding any edge if necessary. If all three edges are active, each has exactly one page incidence. Put $p_B=0$ and include the old triangle itself in the auxiliary system using its actual edges.
* For order four use $p_B=1$. Any opposite pair covers all four faces. Unless the active edges form a four-cycle, buy an opposite pair so that the remaining active edges form a star. Indeed, for at most three active edges buy an active opposite pair if one exists, and otherwise buy a pair containing one active edge if possible. Four active edges outside the cycle case form a triangle with a pendant edge. Buy the pendant edge and its opposite. In each case the face opposite the star center avoids all remaining active edges.
* In the four-cycle case each active edge carries just one page incidence. Replace the two edges of each opposite pair on the cycle by a single resource, making two resources in total. Fix no cover yet. In any auxiliary matching the selected spokes in this block include at most one from each pair. They form a star and leave an old face available. If an auxiliary cover requests $j$ of the two resources, buy both edges of every requested pair. If $j=0$ buy one arbitrary pair. This covers the block and realizes the requests at cost $2,2,4$ for $j=0,1,2$, respectively, always at most $2+j$.
* For order five use $p_B=2$. Buy edges within the parts of a $2+3$ split, at cost four. Choose a split leaving at most two active edges crossing. The mean number crossing is $3m/5$ for $m\le5$ active edges. If every split had at least three crossing, then $m=5$ and every split would have exactly three. For each pair $i,j$ this requires $d_i+d_j-2a_{ij}=3$ in the active graph, impossible since two degrees have the same parity. To avoid two edges in a two-triangle packing, take a common point for the two triangles outside the endpoints of those edges. Among the three perfect matchings on the other four vertices, one avoids both. Join its edges to the common point.
* For order six use $p_B=4$. A random balanced split leaves at most $6\cdot3/5$ active edges crossing on average. Choose one leaving at most three. Buy the six within-part edges and all but at most one active crossing edge. A packing of four triangles avoids any one specified edge by relabelling the packing $123,145,246,356$.
* For order $n\ge7$ use a maximum partial Steiner triple system with $p_B$ triples. Buy all within-part edges of a balanced split and every active crossing edge. The mean number of active edges crossing is at most $2\lfloor n^2/4\rfloor/(n-1)$, whose floor is $\lceil n/2\rceil$. This fits the budget. Indeed the [maximum triple packing constructions, §4.2, Notes 4.2.A–C and Theorem 4.2.A](https://faculty.etsu.edu/gardnerr/Design-Theory/notes-Design-Theory-LR2/Design-Theory-LR2-4-2.pdf#page=5) give leaves of sizes $n/2,0,n/2,0,(n+2)/2,4$ in residues $0,1,2,3,4,5$ modulo six. Thus for $n\ge10$ the spare budget after the within-part edges is at least $(n^2-2n-11)/12\ge(n+1)/2$. For $n=7,8,9$ the packing sizes are $7,8,12$ and the spare budgets are $5,4,8$.

Write $D$ for the auxiliary triple system and $p=\sum_B p_B$. The choices above give

$$
\nu(G)\ge p+\nu(D),\qquad \tau(G)\le 2p+\tau(D).
$$

Indeed one can lift a matching and a transversal separately. Every actual shared edge still corresponds to a common resource. A selected actual edge costs one, and the special opposite pairs obey the joint cost bound above. A page erased by a fixed purchase stays covered.

## Structure of the auxiliary system

Only bases can have degree greater than two. Each retained old triangle meets another triple only through an actual edge, and no two retained old triangles intersect. Distinct pages on the same base cannot share a resource, apart from the base itself. In each block, at most one page on that base uses a spoke, by the one-page-per-base observation above.

Pages on different bases can share at most one resource. The only new way to share is through opposite edges of a four-cycle in a block. In this case the tips are distinct vertices of that block. If they also shared a second compressed resource, another block would contain both tips. If the other two spokes coincided as actual edges, the shared edge would join the two tips, again in the first block. Both alternatives are impossible. Thus $D$ is linear.

Call a triple ordinary if none of its points has degree at least three, and let $X$ be the intersection graph of ordinary triples. If a component is a triangle, it contains at most one old triple. Among three ordinary pages, some base occurs just once, since each occurs at most twice. If there are two pages and one old triple, the two pages use different bases by the one-page-per-base rule in that block. In either case a page with a singly occurring base can be packed without meeting any other triple outside the component. Indeed, every other page on that base would be ordinary, since only bases can have degree above two. It would be an adjacent vertex of the same component. Thus the base is private. Its two spoke points meet the two component neighbors at distinct points, both already of degree two. Cover these three ordinary triples at cost two using one shared point and one point of the remaining triple. This step handles every isolated triangle component of $X$.

## The remaining counting argument

We adapt the [single-spine argument, 14 December 2026](https://github.com/1337isnot1337/solved-conjectures/blob/fffcc2be9085aaeda46c08f44d9e32e452affa92/results/tuza-single-spine-triangles/PROOF.md). That proof excludes isolated ordinary triangle components. The preceding paragraph handles them here.

Write $Y$ for the remaining ordinary intersection graph, $r$ for its order and $s$ for its matching number. Its maximum degree is at most three by linearity and the ordinary-degree condition. It has an independent set $I$ satisfying

$$
\sum_{v\in I}(1+d_Y(v)/3)\ge r-s.
$$

Here is a verification of this weighted lemma. Take a largest-cardinality maximizer $A$ of $q(Y-A)-|A|$, where $q$ counts odd components. Each odd component $J$ of $Y-A$ is factor-critical. Otherwise for some $v$ in $J$, Tutte's theorem gives $U$ in $J-v$ with $q(J-v-U)\ge |U|+2$ by parity. Adding $U$ and $v$ to $A$ contradicts maximality. On an even component of order $d$, selecting vertices earlier than their neighbors in a random ordering of that component gives expected total weight at least $d/2$, since $(1+k/3)/(1+k)\ge1/2$ for $k\le3$.

On an odd component of order $d$ we need $(d+1)/2$. A singleton suffices for order one. Otherwise factor-criticality implies minimum degree at least two. At order three some vertex has degree three in $Y$, since the component is not an isolated triangle of $Y$. At order five choose two nonadjacent vertices. At order seven, if at least four vertices have degree three within the component, two are nonadjacent since a four-clique would be a whole component. Otherwise at most two have degree three by parity. The complement then has at least thirteen edges and hence a triangle by Mantel's theorem. At odd orders at least nine the component cannot be complete. Color an odd cycle directly with three colors. In all other cases Brooks’ theorem gives a coloring with at most three colors. Some color class has weight at least $5d/9\ge(d+1)/2$. Add the selected sets and use Tutte–Berge to obtain $(r-|A|+q(Y-A))/2=r-s$.

Pack $I$ in addition to the earlier triangle-component choices. Cover $Y$ at cost $r-s$ by sharing a point on each matched pair. For $B=\sum_{v\in I}(3-d_Y(v))$ the weighted inequality gives $r-s\le 2|I|-B/3$. Extend the packing maximally by $a$ nonordinary pages. Each of the $u$ unrepresented high-degree bases has at least three pages. Every such page meets a packed triple outside its base. An ordinary choice from an isolated triangle component blocks none, the choices in $I$ block at most $B$, and the $a$ added pages block at most $2a$. Hence $3u\le B+2a$. Buying every high-degree base costs $a+u\le 2a+B/3$. Adding the estimates gives $\tau(D)\le2\nu(D)$, as required.

## Reproduction and obstruction

Run `python3 check.py` with Python 3.10 or newer. The [checker](check.py) tests all active edge sets of size at most $n$ in orders three through six, the budget through 10,000 and the original integer inequality on six vertices for every fixed matching size up to relabelling. Expected counts of old graphs are 14,796, 8,829, 5,277 and 3,175. The script also tests all three-way edge assignments on five vertices, finding 8,577 eligible pairs with a nonmatching added set. These checks support the proof and do not constitute formal verification.

The fixed-cover shortcut fails already for a four-clique on $0,1,2,3$ with four pendant vertices $i+4$ attached to $i+1$ modulo four, after inserting $i(i+4)$ for each $i$. Every minimum old cover leaves opposite active edges, so no old face avoids all surviving spokes. The script finds exactly three exceptional labelled supports in order four and verifies $(\nu,\tau)=(4,4)$ on this example. This is a method obstruction only.

## Search and scope

On 24 December 2026 the indexed searches included `Tuza binary matroid packing Fano-free`, `partial Steiner triple systems transversal matching Pasch`, `Haxell Narins Szabo home base linear`, `Tuza diamond-free matching insertion triangle covers`, `site:github.com Tuza diamond-free matching` and `site:x.com Tuza diamond-free matching`. The indexed GitHub and X results are incomplete. The general target and primary source are recorded in [#343](https://github.com/ProgramComputer/open-math-research/issues/343) and [Tuza's article](https://doi.org/10.1007/BF01787705).

The [TUZA-1–26 synthesis, §2 and BP006–BP008](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md) already treats one-triangle restoration from a tripartite triangle hypergraph and up to three arbitrary restored edges over its classified $K_4,K_5$ residual. The classification of equality under restoration applies to the classified residual. The one-triangle restoration result for a tripartite triangle hypergraph gives the inequality. Our argument addresses matchings of unbounded size and all residual clique orders. It does not classify equality. The next question is whether a block containing two cliques sharing an edge can be treated by a similar joint cover rule. The one-neighbor bound currently used for the incidence count can fail there. The [pseudoforest theorem](../../pseudoforest/README.md) imposes a different hypothesis on the deleted edges, requiring that they meet all triangles.
