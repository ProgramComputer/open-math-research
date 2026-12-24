# What high-girth incidence lifts can and cannot prove

[Overview](README.md) · [Sources](sources.md) · Proof, [Independent agent-assisted review](review/lifts-review.md) passed

For a finite simple graph $G$, write $B(G)$ for its two-sorted incidence graph of edge points and triangle blocks. An incidence lift is a finite covering graph of $B(G)$ with the indicated sorts. More explicitly, replace each node by the same number $n$ of copies, and each incidence by a bijection between the two corresponding fibers. The number $n$ is the sheet count. We do not assume that this comes from a covering map of the **original** graph, which would impose different neighborhood conditions.

**Realization lemma.** Every incidence lift $L$ of $B(G)$ has a further finite lift equal, as a two-sorted graph, to $B(G')$ for some finite simple graph $G'$. Moreover there is a map from vertices of $G'$ to vertices of $G$ inducing the covering projections on edges and triangles.

**Integral realization of fractional optima.** Given any finite $G$ and any positive integer $g$, there is a $G'$ with $B(G')$ an $n$-sheet lift of $B(G)$ of girth above $g$ and

$$
\frac{\nu(G')}{n}=\frac{\tau(G')}{n}=\nu^\ast(G)=\tau^\ast(G).
$$

Here $\nu^\ast$ is fractional triangle packing with unit capacity at each edge. Its linear programming dual $\tau^\ast$ assigns nonnegative weights to edges with total at least one on each triangle. In fact one may prescribe any rational optimal pair downstairs as the normalized projection of actual integral solutions upstairs. If $B(G)$ is connected one can take $B(G')$ connected for the optimum-value assertion.

## Proof of the realization lemma

The obstruction in a direct gluing is that two different points might become the same edge, or the graph might acquire a triangle absent from the list of blocks. We prevent both by recording incidence parities.

A further lift can really be necessary. In $B(K_4)$, take two sheets with all bijections the identity except for one transposition on one incidence. Suppressing the degree-two points gives the two copies of the complete graph on the four blocks, with a single pair of corresponding edges switched between copies. This is connected and contains a three-cycle. In a genuine realization, three triangles meeting pairwise on distinct edges force a four-clique. Indeed if the first two are $abc,abd$ then the third must be $acd$ or $bcd$. Since all point degrees equal two, that four-clique exhausts its entire incidence component. The switched example has eight blocks in one component, a contradiction.

Let $I=E(L)$ be the set of incidences of the lift. Form $\widehat L$ with nodes $(p,a)$ for each node $p$ of $L$ and each $a\in\mathbb F_2^I$. On traversing incidence $i$, flip bit $i$. This is a finite lift. The parity vector of the projected walk in $L$ is the difference of its endpoint labels.

For each $v\in V(G)$, take the subgraph $\widehat L_v$ consisting of all points over edges containing $v$, all blocks over triangles containing $v$ and all incidences between them. Make one vertex of $G'$ for each connected component of each such subgraph, retaining the vertex type $v$. A point $(p,a)$ over $uv$ now gives an edge between the two components containing it, of types $u$ and $v$. A lifted block gives three such edges forming a triangle since at each corner its two corresponding points are connected through the block. No loops occur.

**No parallel edges.** Suppose $(p,a)$ and $(q,b)$ over $uv$ give the same edge. Project a path joining them in $\widehat L_u$ and another in $\widehat L_v$. They have the same parity vector $a+b$, supported only on incidences of points over $uv$. Those incidences in $L$ form a forest of disjoint stars, one per point over $uv$, since each triangle block has only one point over this edge. The mod-two boundary of this vector is $p+q$. If $p\ne q$, that is impossible because a boundary has even size in each component. Otherwise the vector is zero, since a nonempty subforest with edges has a leaf. Thus $p=q$ and $a=b$.

**No missing blocks.** Take any graph triangle of $G'$ with vertices of types $u,v,w$. They are distinct and project to a triangle $T$ of $G$. Denote its three edge points in $\widehat L$ by $(p_e,a_e)$ for $e\in\lbrace uv,vw,wu\rbrace$. At each corner, say $u$, choose a path between the two relevant points in $\widehat L_u$ and write $z_u$ for its projected incidence parity vector. Then

$$
z_u+z_v+z_w=0
$$

because the endpoint labels cancel. Thus $z_u$ uses only points over $uv$ or $uw$, and correspondingly at the other corners. The vector $z_u$ has even degree at every block since both its endpoints are points. A block contributing to $z_u$ must therefore involve both $uv$ and $uw$, so it lies over $T$. Every such block uses both incidences or neither. The same applies for $z_v,z_w$. Cancellation at each incidence forces the three paths to select the same subset of blocks over $T$.

Different copies of $T$ have distinct neighbors over $uv$ because the corresponding incidence is a bijection. The boundary of $z_u$ has only one point of type $uv$, namely $p_{uv}$. Hence exactly one block $t$ was selected, and its three neighbors are the $p_e$. Moreover

$$
a_e+\mathbf e_{(p_e,t)}
$$

is independent of $e$ by comparing the two labels at each corner using its path parity. This common vector is exactly the label needed to lift $t$ to a block adjacent to all three graph edges. It is unique. The block correspondence and the realization lemma follow.

If the incidence graph has finite girth $b$, any cycle of length at most $b$ in this parity lift would project to a nonbacktracking closed walk of length at most $b$. Such a walk must be a simple cycle of length $b$, whose incidence parity is nonzero. This contradicts closure in the lift. Iteration thus gives arbitrarily large girth. For a forest no iteration is needed for girth, but the realization lemma still applies. This general parity lift can be very large. The [separate coset construction](local.md) controls order in its special regular family.

## Realizing packing and cover choices together

First realize the fractional packing and cover on possibly different abstract lifts. For a rational fractional packing $x$ take $n_1$ clearing its denominators. Select $n_1x_T$ copies of each triangle $T$. At each edge $e$ assign the selected incident block copies to distinct copies of $e$, possible by $\sum_{T\ni e}x_T\le1$. For each separate incidence extend the assigned injection to a bijection. This gives an integral packing on a lift.

For a rational optimal cover $y$, every $0\le y_e\le1$ by optimality. Clear its denominators using $n_2$. Pay $n_2y_e$ copies of each edge. For the three incidences of a triangle $T$, choose three subsets of its $n_2$ copies of sizes $n_2y_e$ whose union is the entire fiber. For instance take consecutive runs of these lengths on a cyclic list, beginning each immediately after the preceding run, since the sum is at least $n_2$. Make the incidence bijection at $e$ map the chosen subset to the paid copies of $e$ and the complement to the unpaid copies. This gives an integral cover.

Take the fiberwise product of the two lifts. A node now has pairs of copy indices and each incidence acts by the two respective bijections on the two coordinates. Pulling back the packing under the first projection and the cover under the second preserves feasibility since each projection is locally bijective. It preserves each projected frequency too. Apply the realization lemma and, as needed, successive parity lifts. Pull back both choices throughout. Their sizes are equal by linear programming duality, so both are optimal. If the base is connected, each component of the final lift covers the base with constant sheet count. The projected packing in a component gives a feasible fractional packing after dividing by its sheet count, and similarly for its cover. Equality of total integral sizes forces equality in each component, giving the same normalized objective. A single component is graph-realizable by retaining just its graph edges since every triangle through one such edge lies in that component. Its projected solution need not be the prescribed optimum if there are several.

## Consequence for the unrestricted problem

For **every** incidence lift realized by a graph, dividing the projected packing and cover by the sheet count gives feasible fractional solutions. Thus the supremum of normalized packing numbers and the infimum of normalized cover numbers over graph-realized lifts both equal $\nu^\ast$, even restricting to any prescribed lower bound on girth. The tempting existence test $\tau(G')\le2\nu(G')$ upstairs consequently carries no information beyond what holds automatically for every $G$.

For $K_4$, the fractional optimum is two, using weights $1/2$ on its four triangles and $1/3$ on its six edges. The base graph has packing number one because every two triangles meet in an edge. Conversely take a five-cycle and a new vertex adjacent to all its vertices. Its five triangles correspond to consecutive pairs of spokes. The integral cover number is three, since no two edges cover five triangles and three alternating spokes suffice. Half weights on spokes and half weights on triangles give fractional optimum $5/2$. These two examples show why neither integral direction transfers without a loss. Neither is a counterexample to Tuza.

The constructive step for fractional solutions is a graph-cover realization of consistent local marginals, a familiar method in graphical models. The point that needs proof here is the correction to a **simple graph with exactly the intended triangles**. We do not infer this from general factor-graph theory.
