# Paw-core local edge reduction

## Statement and scope

Let $G$ be a finite simple graph, every edge of which belongs to at most four triangles. Suppose $uv$ has exactly four common neighbors and their induced graph is a triangle with a pendant edge. Let $A_u$ be the vertex set of the connected component of $G[N(u)]$ containing $v$, and define $A_v$ symmetrically. Let

$$
C=\{u,v\}\cup(N(u)\cap N(v)),\qquad
P_u=A_u\setminus C,\quad P_v=A_v\setminus C.
$$

Assume $|P_u|,|P_v|\leq6$. No bound is placed on endpoint neighbors in other link components, on their number, or on other vertex degrees.

The finite computation described below supplies an edge-disjoint triangle packing $S$ and an edge set $X$ satisfying $|X|\leq2|S|$, covering every triangle through either endpoint whose other vertices belong to its specified component. Every packed edge outside the two endpoint stars lies in $X$. Every packed endpoint spoke leads to the specified component. Therefore

$$
F=X\cup\{uz:z\in A_u\}\cup\{vz:z\in A_v\}
$$

is a nonempty edge reduction: $X\subseteq F$, $E(S)\subseteq F$, and every triangle using an edge of $F$ meets $X$. The edge $uv$ is in $F$.

For $H=G-F$, a triangle packing of $H$ is edge-disjoint from $S$, and a triangle cover of $H$ together with $X$ covers $G$. Consequently

$$
\nu(G)\geq\nu(H)+|S|,\qquad
\tau(G)\leq\tau(H)+|X|.
$$

Thus $\tau(H)\leq2\nu(H)$ implies $\tau(G)\leq2\nu(G)$. This is a local supporting lemma. It does not classify all codegree-four common-neighbor graphs or prove the full degree-eleven case of Tuza's conjecture.

## Forced side structure

Label $u=0,v=1$. Label the triangle of common neighbors $2,3,4$, with the pendant common neighbor $5$ adjacent to $2$. The core has edges

$$
01,\quad 0i,1i\ (2\leq i\leq5),\quad 23,24,34,25.
$$

Call $3,4,5$ the three boundary tips, in that order. In the link at $u$, vertex $v$ and common neighbor $2$ each already have degree four, so cannot have private contacts. Tips $3,4$ each have degree three and allow at most one private contact each. Tip $5$ has degree two and allows at most two distinct private contacts. The same holds at $v$.

Each private vertex's degree in its side graph, including contacts, is at most four. Every connected component of the private induced graph has a boundary contact, by the definition of $A_u,A_v$. Conversely, the finite screen includes every private graph and contact pattern satisfying these necessary conditions. It may include graphs ruled out by other ambient constraints; this only enlarges the family to be handled.

The private sets are disjoint, since any vertex adjacent to both endpoints would be an additional common neighbor. Unspecified edges between the private sets cannot form a triangle through either endpoint. All triangles through an included spoke stay within the corresponding connected link component. Thus no arbitrary ambient extension creates a new triangle involving a deleted spoke outside the checked component.

## Ordinary matching transfer

For one endpoint, write $P$ for its private graph, with $n\leq6$. A boundary state consists of masks $s,c\in\{0,\ldots,7\}$: $s$ marks tip spokes used in the core packing, and $c$ marks tip spokes selected in the core cover. Coordinates are indexed by $8s+c$.

A side transfer chooses a matching $M$ on private-private and private-tip edges avoiding every tip marked in $s$. It chooses a private vertex set $Q$ such that every side edge either belongs to $M$, meets $Q$, or meets a tip marked in $c$.

Append triangles $uab$ for $ab\in M$, matching edges $M$ to $X$, and spokes $uq$ for $q\in Q$ to $X$. These triangles are edge-disjoint and avoid spent core spokes. They cover every private-edge or contact triangle at $u$. The added deficit is

$$
(|M|+|Q|)-2|M|=|Q|-|M|.
$$

The ordinary profile gives the minimum such value at each coordinate. The producer computes it by enumerating $Q$: the uncovered side edges must form a forced matching, then an exact matching recurrence optimally extends it away from its endpoints and the forbidden tips. The separate Python reconstruction enumerates all $M$ first and computes a minimum private vertex cover of the remaining edges after discarding covered-tip edges. These are different exact procedures.

## The contact-triangle transfer

If tips $3,4$ share a private neighbor $b$, there is a triangle $34b$ avoiding the endpoint. Choose it in the packing. This requires core edge $34$ to be unused by the core packing and selected in the core cover. Select the two other edges $3b,4b$ in $X$, remove them from the side graph, and apply an ordinary matching transfer to the remaining side edges.

The two extra selected noncore edges and one extra packed triangle contribute deficit zero. The already selected core edge $34$ is counted in the core cover. Thus the contact profile is the ordinary matching profile after removing $3b,4b$, with no extra side cost. Removing these edges ensures that the side matching is edge-disjoint from $34b$. Private vertices may still be shared by triangles when their edges are disjoint.

There is at most one such contact triangle on a side, because tips $3,4$ have at most one private contact each. More importantly, both sides cannot offer one: core edge $34$ already has common neighbors $u,v,2$, and one private contact from each disjoint private set would give five common neighbors. The codegree-four hypothesis excludes that pair type. A contact triangle supplied by a vertex in an ignored component is impossible, because its contacts would join it to the core component.

## Finite certificate calculation

For every $n=0,\ldots,6$, enumerate each simple private graph of maximum degree at most four up to isomorphism, then all ordered contact choices: none or one private vertex for each of tips $3,4$, and a subset of at most two private vertices for tip $5$. Retain exactly the degree-bounded patterns in which every private component has a contact. The exhaustive labelled-graph check verifies all isomorphism-class coverage at these orders.

There are 63,873 retained patterns. Of these, 58,452 do not offer a contact triangle and 5,421 do. The producer gives 8,207 distinct joint profiles, storing both ordinary and contact values when a contact triangle is available.

For sides without a contact triangle, take the coordinatewise maximal ordinary profiles; there are 49. For sides with a contact triangle, take the coordinatewise maximal concatenated ordinary/contact profiles; there are five. Every raw profile is dominated by a frontier profile in its own class. A dominating profile has at least as great a transfer cost at every boundary coordinate, so a successful budget for the dominating pair gives a successful budget for the actual pair. The actual side's matching and private cover are chosen for that boundary coordinate; the frontier graph itself need not embed in the actual graph.

For the core, enumerate every triangle packing used-edge state and every core cover of the endpoint triangles. Retain only pairs in which every packed edge avoiding the endpoints lies in the core cover. There are 68 packing-edge states. Keeping one representative per used-edge set is exact: the number of packed triangles is the used-edge count divided by three, and the boundary masks and forced edges depend only on that set. For each pair of boundary coordinates, minimize the core deficit $|X_0|-2|S_0|$.

Do this both without a contact triangle and with $34$ forced selected and unused. The latter core table is used when one side supplies $34b$. There are $49\cdot50/2=1,225$ unordered pairs without a contact triangle, plus $49\cdot5=245$ pairs with exactly one contact side. Swapping endpoints handles either physical location of the contact side. The excluded pair type with two contact sides is impossible in the ambient graph.

All 1,470 allowed frontier pairs have a boundary choice with nonpositive total deficit. The committed [compact certificate file](certificates.json) records the frontier representatives, core packing/cover templates, and the selected boundary coordinates for every pair. Only seven selected rules need a contact triangle. The verifier independently recomputes every frontier profile by the matching-first procedure, reconstructs each combined graph and certificate, and checks triangle validity, edge-disjointness, every spent nonspoke edge, all marked triangles, and the budget inequality.

The core packing, side matchings, and optional contact triangle together supply $S$. Their cover edges supply $X$. The profile argument ensures they meet the local conditions in the statement. The component argument then proves ambient safety for $F$, completing the proposed finite local reduction.

## Verification scope

The [one-command replay](README.md) checks the producer's complete raw enumeration, every row's domination by the relevant frontier, the committed compact certificate data, the independent matching-first calculation for all 54 frontier representatives, and all 1,470 assembled positive certificates. It separately checks the admissible contact-pattern counts and all small-order generator coverage.

The producer’s replay checks all raw profiles and reconstructs each frontier certificate. A separate reviewer subsequently recomputed every raw profile by a matching-first method and checked the ambient argument. Formal coverage is ⬜ None. [Independent review](../review/paw-peer-review.md)
