# A four-vertex path forces a reduction

## Statement

Let $G$ be a finite simple graph, with $\Delta(G)\leq11$, in which every edge lies in at most four triangles. If some edge has exactly four common neighbors inducing $P_4$, then $G$ has a nonempty edge reduction. Equivalently, there are a nonempty edge set $F$, a triangle packing $S$, and $X\subseteq F$ with

$$
E(S)\subseteq F,\qquad |X|\leq2|S|,
$$

such that every triangle using an edge of $F$ meets $X$. Therefore Tuza's inequality for $G-F$ implies it for $G$.

The [independent review](review/README.md) checks the local theorem and its finite enumeration. Lean or Rocq coverage is ⬜ None.

## Necessary structural exclusions

Suppose no edge reduction is available. An edge in zero triangles can simply be deleted. For an edge in exactly one triangle, pack that triangle and select its other two edges, giving a reduction on the original edge. Consequently every edge has triangle-codegree at least two.

The previously reviewed [diamond/clique](../diamond-neighborhood.md), [paw](../paw/proof.md), and [four-cycle](../four-cycle/README.md) reductions imply that the four common neighbors of any edge induce at most three edges. These are exactly the exclusions for common-neighbor graphs with at least four edges: at four edges the graph is a paw or a four-cycle, at five it is a diamond, and at six it is $K_4$.

The finite screen below uses only these necessary conditions and the maximum triangle-codegree bound. If one of these exclusions fails in $G$, the corresponding earlier reduction proves the theorem instead.

## Core and private sides

Label the marked edge $01$ and its common path $2-3-4-5$. The core edges are

$$
01,\qquad 0i,1i\ (2\leq i\leq5),\qquad23,34,45.
$$

At each endpoint retain the link component containing the opposite endpoint. It includes the other five core vertices and at most six private vertices. The two private sets are disjoint because an intersection would be an additional common neighbor.

At either endpoint the common vertices $2,5$ have two available private contacts each, and $3,4$ have one each: their link degrees cannot exceed four. A private vertex's internal degree plus contacts is at most four. Every private component meets a common vertex, since otherwise it would lie in another endpoint link component and would not be retained.

For every private graph on $n\leq6$ vertices, the screen enumerates every ordered contact choice with capacities $(2,1,1,2)$, allowing one private vertex to contact multiple common vertices. It retains exactly those satisfying the private degree bound and the component-contact condition, followed by the local structural tests below.

Construct the core with one private side and its endpoint spokes. For every locally observed edge, reject an observed codegree above four. If its observed codegree is four, its entire common-neighbor set is known by the ambient upper bound; reject four or more observed edges among those common neighbors. Additional vertices outside the model cannot invalidate this rejection: they would be fifth common neighbors. For a spoke at the modeled endpoint, the observed codegree is exact because its whole link component is present; only for those spokes also reject a codegree below two.

All these tests are necessary for an ambient graph having no previous reduction. They may retain patterns ruled out by additional ambient conditions, which is harmless.

## Side transfer with private triangle packings

Write $D$ for the private edges and private-common contacts on one side. A boundary coordinate is $16s+c$, where $s,c\in\{0,\ldots,15\}$ respectively mark common spokes already used by the core packing and selected by the core cover, ordered $2,3,4,5$.

Choose an edge-disjoint triangle packing $A$ entirely in the private graph. Choose a matching $M$ in $D-E(A)$ avoiding the common vertices marked in $s$. Choose a private set $Q$ so that every edge of $D-E(A)$ either lies in $M$, meets $Q$, or meets a common vertex marked in $c$.

Append $A$ and the endpoint triangles on $M$ to the packing. Append $E(A)$, the matching edges $M$, and endpoint spokes to $Q$ to the cover. The triangles are edge-disjoint, and the matching avoids core spokes already spent. Every triangle at the endpoint using private vertices is covered. The added deficit is

$$
3|A|+|M|+|Q|-2(|A|+|M|)=|A|+|Q|-|M|.
$$

The profile is the minimum of this cost at each boundary coordinate. Different coordinates may use different choices; only the coordinate supplied by the selected core template is used in the final construction.

The producer enumerates every private triangle packing by its remaining edge set. Equal remaining graphs can be merged: the number of triangles packed is the removed-edge count divided by three, and later choices depend only on the remaining graph. For a fixed remainder and $Q$, every private edge outside $Q$ is forced into $M$, so these edges must be a matching. Enumerate each matching choice among the contact edges, with distinct private endpoints disjoint from the forced matching. A maximum matching on the free private vertices completes $M$. An exact least-vertex recurrence computes that maximum. The cover must select each common spoke having a contact edge still uncovered by $Q$ and $M$; subset minima allow any larger supplied cover set and any smaller set of matching-used common vertices.

These choices exhaust the stated side interface. No contact triangle using a core path edge is required.

## Singleton and pair composition

For a singleton endpoint, the link core on the opposite endpoint and the four common vertices has its four spokes and path edges. Enumerate every core matching and every vertex cover of the edges outside that matching. This is the WKE construction, supplying a cost and boundary coordinate for the side. A nonpositive total cost reduces the spokes into that link component.

First apply this test using no private triangles. If it fails, compute the profile permitting all private triangle packings and repeat. Of the 460,610 retained side patterns, ordinary singleton reductions handle 421,144 and the augmented construction handles another 9,793.

For the remaining 29,673 sides, use the fourteen explicit [core packing/cover templates](core-templates.json). Each is checked directly: its triangles are valid and edge-disjoint, its cover meets every core triangle, every spent path edge lies in its cover, and its recorded coordinates and deficit equal the actual ones.

Only thirteen side coordinates appear in these templates. Retain the coordinatewise maximal side vectors on those coordinates; there are 43. Every remaining side vector is dominated by such a vector. A larger vector has at least as large a cost at every usable coordinate, so any successful budget for two dominating vectors also supplies a successful budget for the actual sides. The maximal graph representatives need not embed in the actual graph.

For all $43^2=1,849$ ordered pairs, one of the fourteen templates gives

$$
|X_0|-2|S_0|+p(16s_0+c_0)+q(16s_1+c_1)\leq0.
$$

The worst minimum is zero. Endpoint-swapped templates are included, and the check covers every ordered pair; it does not assume that a template has a usable orientation without checking it. The committed [result](results.json) supplies the maximal representatives and all 256 profile entries for each. The one-command replay recomputes these data.

## Ambient extension

Let $F_0$ be the spokes into the retained link component at one endpoint in the singleton case, or at both endpoints in the pair case. A triangle using a spoke in $F_0$ lies in the corresponding component. Its link edge lies in the core, in a private packing $A$, or in one of the remaining side graphs, and the construction covers it in every case.

An unspecified edge between private sides cannot appear in a triangle at either endpoint, since the opposite private side is not in that endpoint's neighborhood. Other endpoint link components cannot supply a triangle on an included spoke, because that would join the components. Thus arbitrary ambient edges create no missing cover obligation on $F_0$.

Every packed edge outside $F_0$ lies in $X$. Define $F=F_0\cup X$. Then $E(S)\subseteq F$, $X\subseteq F$, and every triangle using $F$ meets $X$. The set is nonempty because a marked component contains the opposite endpoint, so $01\in F_0$.

A packing of $G-F$ is disjoint from $S$, and a cover of $G-F$ together with $X$ covers $G$. Therefore

$$
\nu(G)\geq\nu(G-F)+|S|,\qquad
\tau(G)\leq\tau(G-F)+|X|.
$$

The reduction follows, conditional on the recorded exact finite calculation. The implication concerns graphs with the stated local configuration.

## Reproduction and review status

Run the command in the [README](README.md). The driver starts with all labelled private graphs and partitions them into their full relabelling orbits, independently of nauty. It verifies the fourteen positive core templates, builds and runs the producer, and compares every reported result field and maximal representative with the committed file. The [verification record](verification.json) records the command environment and source hashes.

The [independent matching-first replay](review/README.md) checks the 460,610 admissible sides and the fourteen core certificates. The framework and boundary method build on Puleo’s reducibility definition and the reviewed diamond, paw and four-cycle packages.
