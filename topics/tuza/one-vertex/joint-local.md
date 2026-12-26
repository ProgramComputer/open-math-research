# The marking condition for a first failure of the joint bound

Proposed structural result for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No formal verification or priority claim.

## 1. Marking at equality

We use Ruilin Shi's [joint assertion and definition of a first failure, Section 2](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L135-L170). In a finite simple graph, let $\tau$ be the minimum number of edges meeting every triangle and let $\nu$ be the maximum number of edge-disjoint triangles. The joint assertion is $\tau\le2\nu$, with equality only when every triangle component is a four-clique or a five-clique. Here triangles are adjacent by sharing an edge. A first failure of the joint assertion violates it but has no proper subgraph violating it. In this note a **classified** graph allows both kinds of clique component.

**Theorem 1.** If $G$ is a first failure of the joint assertion, delete any vertex $z$. In $H=G-z$ mark all vertices whose links in $H$ are nonbipartite. Repeatedly mark the last vertex of a triangle with two marked vertices. Every vertex of $H$ becomes marked.

This is the [marking theorem](marking.md) at a different threshold. A first failure for the inequality alone has $\tau=2\nu+1$. Here a first failure has $\tau=2\nu$ and smaller graphs may contain five-clique components. Both differences matter. The [two-link equality proof](two-equality.md) handles the change in threshold for graphs where each base triangle has two vertices with bipartite links. We show that it is enough to impose that rule locally. The key point is that all reductions classified in that argument leave the unexamined vertices and their mutual edges intact. This prevents any new kind of clique component from entering the proof.

**Corollary 2.** Suppose a graph can be emptied by repeatedly deleting a nonempty group of vertices with the following property in the current graph. Temporarily omit one optional vertex $z$ outside the group. Each group member has a bipartite link in what remains, and no triangle there has exactly one group member. The omitted vertex may change at each step and stays for the next step. Then the graph satisfies the joint assertion. Further, a graph from which deleting one edge or the three edges of one triangle gives such a graph satisfies Tuza's inequality.

## 2. The classified remainders

Assume Theorem 1 fails, and let $A$ be the vertices left unmarked, called active. Keep these labels in every subgraph. The inactive vertices form $I=V(H)\setminus A$. In comparisons below the active set stays fixed, even when a cited argument calls a smaller graph $A$. A base triangle avoids $z$ and a spoke is an edge to $z$. Every base triangle containing an active vertex contains at least two. Thus every edge in the base link of an active vertex has at least one active endpoint, and no base four-clique contains an active vertex.

By [Shi, Lemma 2.1](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L170-L212), $G$ is a single unclassified triangle component with $\tau(G)=2\nu(G)$. Every edge lies in at least two triangles, and two adjacent edges in a four-clique cannot both lie in just two triangles. In particular all degrees are at least four. A vertex of degree three would have a triangle as its link.

Call a subgraph retaining $z$ regular if it retains all inactive vertices, every edge between them and all their existing spokes. It can delete active vertices and edges touching them. A vertex with its spoke present is positive. All other base vertices are negative.

**Lemma 3.** Let $J$ be a regular subgraph or one obtained from a regular subgraph by deleting one further spoke. If $J$ is classified, every triangle component of $J$ is a four-clique containing $z$. Such components are disjoint outside $z$.

**Proof.** Consider a clique component $K$ of the subgraph. Its exposed edges are those lying in triangles of $G$ outside $K$. We use [Shi, Lemma 2.2](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L213-L246). A five-clique cannot have all exposures incident to one vertex. In either clique type, a minimum cover cannot contain all exposed edges, by that lemma with the retained edge set empty.

If $K$ avoids $z$, all its vertices are inactive. No base triangle external to $K$ can expose an edge of $K$. A third active vertex violates the rule on triangles, and a third inactive vertex would preserve the whole triangle in the subgraph. At most one vertex of $K$ has its spoke in the subgraph. Two would give a triangle through $z$ sharing an edge with $K$. Thus at most two vertices of $K$ have their spokes in $G$, and at most one edge is exposed. A minimum cover of either clique can contain any single edge. This is impossible.

A five-clique containing $z$ would have four inactive base vertices. As above none of its base edges could be exposed. Only the spokes could be exposed, also impossible. The disjointness assertion follows since two such four-cliques sharing another vertex would share its spoke. $\square$

In particular, in such a classified remainder no triangle contains a negative vertex. The subgraph induced by the positive base vertices consists of disjoint triangles and isolated vertices. These are exactly the structural facts about classification needed below.

## 3. Spokes near active vertices

**Lemma 4.** Every original vertex of $A\cup N_H(A)$ sees $z$ in $G$.

**Proof.** First take any active $x$ and a maximum matching $M$ of its base link. The remainders $G-x-M$, and $G-x-M-uz$ when a positive neighbor $u$ is missed by $M$, are unclassified. Indeed Lemma 3 applies since all edges of $M$ have an active endpoint. In a four-clique of such a classified remainder choose a base vertex $c$ not adjacent to $x$, possible since the base has no four-clique containing $x$. An edge at $c$ outside this clique lies on no remaining triangle. It can gain at most one triangle on restoration, since $x$ is not a neighbor of $c$ and the other deleted edges form a matching on neighbors of $x$ when $xz$ is present. When $xz$ is absent there is no extra deletion $uz$. Thus no such outside edge exists, leaving degree three at $c$. If the remainder is triangle-free, the same argument at a nonneighbor forces $x$ adjacent to every other vertex. The base graph is then a cone on the bipartite base link at $x$, so is locally bipartite, excluded by [Theorem 1 of the one-vertex equality proof](equality.md).

Consequently $xz$ exists and $G-x-M$ is near-tight, meaning $\tau=2\nu-1$, by the payments in Lemma 4 of the one-vertex equality proof. This holds for every active vertex.

Now suppose some inactive $t$ adjacent to an active $x$ misses $z$. We apply the [missing-spoke proof](missing.md), restricting exchanges to regular graphs with all surviving active vertices positive. The initial matched edge $yt$ at $x$ has $y$ active. To verify the starting condition there, $x$ has a second neighbor $a$ in the link of $t$ besides $y$, since $xt$ is in two triangles and $tz$ is absent. This $a$ is active. The edge $at$ also has a second triangle, say $atb$ besides $atx$. We have $b\ne y$ since a base four-clique at $x$ is impossible. The edge $ab$ cannot be deleted by $M$ for the same reason. Thus after removing $x$ and then $y$ the link at $t$ still has an edge. This replaces the original starting argument by an odd cycle.

Here are the remaining checks on that proof.

* All deleted vertices are active. Matching edges at active vertices have an active endpoint. The temporary removal of the spoke $yz$ is at an active vertex. All uses of classification, including after deleting $uv,az$ in the last section of that proof, fall under Lemma 3 above. In the last deletion $uv$ belongs to the link at the active $y$ and one further spoke is allowed.
* For each descent, the partner of the fixed negative $t$ in the link of the active center must be active. Whenever a negative vertex belongs to a base triangle containing an active vertex, both other vertices are active. Thus every required spoke at those other vertices is present. A newly restored base triangle on a matching edge with a negative endpoint has this same property.
* A deleted matching edge cannot be in the link of $t$ away from the center, because this would give a base four-clique at the active center. In the uniqueness argument of Lemma 4 of the missing-spoke proof, the only forbidden triangle in the link of $t$ uses the active center $y$. This too would give a base four-clique there. No claim about the rest of the link of $t$ is needed.

These checks give the contradiction of Section 4 of the missing-spoke proof and prove Lemma 4. $\square$

In particular no negative vertex in $G$ has an active neighbor. If there is a negative vertex, it lies on a base triangle consisting entirely of inactive vertices. Such a triangle survives in every regular subgraph, even with one further spoke deleted. So in that case Lemma 3 actually **forbids all such classified remainders**. We will give the argument uniformly, retaining the classified alternative whenever it arises.

## 4. Localizing the two-link proof

All comparisons from now on are in regular subgraphs retaining every surviving active spoke. For this section only, call two vertices base neighbors if they are adjacent positive vertices other than $z$. All base neighbors used at active centers are unchanged by this convention, by Lemma 4. A matching edge at an active center still has an active endpoint. Restoring any such edge cannot create a triangle through a negative vertex, since its active endpoint has no negative neighbor.

We detail the transfer to [the two-link equality proof](two-equality.md) and [the one-vertex equality proof](equality.md) on which it depends.

### The initial comparison

At any active $x$, a maximum matching $M$ of its base link is perfect. If it missed $u$, that vertex would be positive by Lemma 4. Using $xuz$ in addition to the matching triangles and paying $xz,uz$ beyond the matching and link cover payments would force $G-x-M-uz$ classified, already excluded. Also the link has minimum degree at least two by the forced-edge saving of Lemma 4 of the one-vertex equality proof.

The initial comparison in Section 2 of the two-link equality proof now holds. In particular for a matching edge $yt$ with $y$ active, both endpoints retain positive base neighbors after deleting $x$ and $M$. Each has a second neighbor besides its matching partner in the link at $x$, and that neighbor is positive by Lemma 4 above. The active $y$ starts with at least four base neighbors. Thus after restoring $yt$ it has at least three positive base neighbors and classification is impossible by Lemma 3.

Minimize over regular comparisons retaining all surviving active spokes, with both endpoints having positive base neighbors before restoration. As before the initial endpoint $y$ must be active. In the smaller comparisons below, all centers deleted are active, all matching edges touch an active vertex, and all relevant neighbors at these centers are positive.

### Matching number and the first exposed set

Lemma 3 of the two-link equality proof still applies, including its alternative spoke. We spell out the uses of the cone condition.

* In the avoidance argument of Lemma 6 of the one-vertex equality proof the edge $vt$ belongs to a base triangle at the active center. Thus $vt$ has an active endpoint, and deleting it and one spoke preserves the hypotheses of Lemma 3 above. Every new triangle on $vt$ uses a positive third vertex or $z$. The argument with a classified remainder and one prescribed clique payment is unchanged.
* In Section 4.1 there, $B-uz$ is regular with one further spoke deleted. Its classification gives the stated description of **positive** vertices of the base of $B$, including the star at $u$. No negative triangle is created by restoring $uz$. Switching matching edges preserves regularity, and each restored edge has an active endpoint. Thus both classification tests and the cover savings work on the indicated positive vertices. In Section 4.2 classified remainders are again of the required form by Lemma 3 above.
* In Section 4.3, classification of $B+uv$ again gives only four-cliques through $z$. In the case of an isolated endpoint $u$ we need only that $u$ has no positive base neighbor. Indeed this makes $uz$ unused in any triangle. Also $uv$ has an active endpoint, so restoring it creates only $uvz$. These observations give both final switches in the proof of Lemma 3 of the two-link equality proof.

Thus adding $t$ to the link at $y$ increases the matching number. The exposed set $W_y$ of common neighbors is nonempty. For $w\in W_y$ the graphs called $A,D$ in Lemma 4 of the two-link equality proof are regular, since $wt$ belongs to the link at $y$. All classified alternatives there are again covered by Lemma 3 above. If $t$ has no positive base neighbor in the smaller graph before restoring $wt$, the only base triangle created by restoring $yt$ in the original comparison is $ywt$, since all base neighbors of $y$ are positive. This is all that is needed for the payment $wt$ in that lemma.

One change is needed when two members $w_1,w_2$ of $W_y$ have only $y,t$ as positive base neighbors in $R$. Leave the vertices in place. Pack $yw_1z,tw_2z$, delete their six edges and pay $yz,tz$. This step may remove two inactive spokes. It uses only $\tau\le2\nu$ on a proper subgraph, so we need no classification here. All triangles on $w_iz$ meet these payments. Any base triangle on $yw_1$ or $tw_2$ would require a further positive neighbor, since both edges have an active endpoint and $yt$ is absent. The same strict saving follows. The single-member cover argument is unchanged. Hence there is a member with a further positive base neighbor, and $t$ is active.

For the argument excluding another member $w_0$ with no further positive neighbor, the only needed fact is that $tw_0,w_0z$ lie on no triangle of $D-tz$. This follows since $t$ is active and is the only positive base neighbor of $w_0$ in $D$. Consequently Lemma 5 of the two-link equality proof gives disjoint exposed sets, using the alternative spoke at the now active second center.

### The last classification

Apply Section 4 of the two-link equality proof. All matching and cover choices are at active centers. The graph there called $C-uz$ is regular with at most one further spoke deleted. Its classification, forced by the two packing tests, gives only four-cliques through $z$ by Lemma 3 above. In particular if $G$ had any negative vertex we already have the contradiction noted after Lemma 4. Otherwise $G$ is a cone. All remaining payments and packings are exactly those of that section. They force the restoration $D$ classified, a contradiction. This proves Theorem 1. $\square$

## 5. Consequences

**Proof of Corollary 2.** Suppose the graph admitted a first failure of the joint assertion as a subgraph. Consider the first deleted group meeting this failure. The intersection is still nonempty and has the two required properties in the failure, after the specified exception if present. If there is no exception in the failure, keep one vertex $x$ of the intersection and omit any other vertex of the failure. There is such a vertex since the failure contains a triangle. Restrict the group to the surviving vertices. Its bipartite links persist and no surviving triangle meets it exactly once. In both cases marking cannot reach the surviving group, contradicting Theorem 1.

The group condition excludes five-cliques since the first group touching one would contain a vertex with a triangle in its link even after one omission. Thus if the remaining graph after an extra edge or triangle deletion is classified, only four-clique components are present. Section 6 of the one-vertex equality proof then gives the extra deletion assertion. $\square$

The unrestricted joint assertion and Tuza's unrestricted inequality remain open. A nonempty group that the marking process cannot enter contradicts first failure.
