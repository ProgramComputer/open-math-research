# Three color classes of unit requests

Proposed proof toward Tuza, 25 December 2026. [Agent-assisted review](pair-review.md) passed. No formal verification.

## Statement

Fix a maximum packing of $k$ triangles. Choose $r$ type 3 exceptional owners, leaving $m$ other exceptional owners. A demand is a triangle using exactly two chosen owner edges and an edge of the residual graph $R$, or using three different chosen owners. For each demand suppose we can designate two of its owner positions whose opposite spokes are packed edges of *different* four-clique units with the same label, or with two labels that are incident unused edges of one five-clique unit. A label is the shared edge opposite the packed spoke in its unit. The [pair theorem](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange) and [triple localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md) supply this for all pair demands and for the first and second cases of triple localization.

Use the union of these designated positions, each counted once. Within one label, collect together positions using the same unit. Call each such collection a group. Suppose that **each label either has no group of size above one or involves at most three positions in total with at least two groups and its label belongs to no five-clique unit.** There is no bound on the number of labels, owners or demands. Then

$$
\tau(G)\le 2k+m.
$$

## Proof

The main idea is to construct three covers at once. Each unit can grant one distinct spoke in each cover. Granting the same label several times pays for the positions which we cannot omit from that label.

Take one representative of each group. Join its owner and its unit by an edge in a bipartite graph. Its degrees are at most three. At an owner this follows from its three positions. At a unit each representative uses a different packed edge and the unit has one packed face. Color its edges properly with three colors. For completeness, add isolated vertices to balance the sides and add edges, allowing parallels, between vertices of positive remaining deficiency until every degree is three. The sum of deficiencies agrees on the two sides throughout. In a positive regular bipartite multigraph each set on the left has at least as many neighbors by degree counting. Repeatedly take a perfect matching by Hall's theorem and delete it to obtain the three colors. Restrict the coloring to the original edges.

In each five-clique the edges outside the two packed triangles form a four-cycle. Fix either perfect matching in that cycle. Include it in the unit cover by taking one of its edges as the pair and the remaining vertices as the triple, buying all internal edges of the two parts. Call each label bought in these matchings protected. At least one of every pair of incident cycle edges is protected.

For one color, use the corresponding matching. Take minimum unit covers, prescribing the packed spoke of every matched representative. A prescribed four-clique takes that spoke and its opposite label edge. Prescribe at most one spoke per unit. Buy all edges of the other $m$ exceptional owners. At a matched owner the designated purchases below include the representative position. Its opposite spoke is already paid at its unit. For each unmatched chosen owner buy an arbitrary position and its opposite spoke at cost at most two. Each such opposite pair meets the owner and all its pages.

On each label buy all designated positions, except that we may omit all positions in **one unmatched group** for each unprotected label. If there are several such groups omit a largest. This rule includes every matched representative. It hits every demand since its designated positions are in two different groups of one label, or at least one has a protected label.

Consider first a protected label with $h$ positions. These occupy $h$ groups by hypothesis. Each group appears in the matching once over the three colors. Every such appearance saves a full duplicate payment because the label was bought at a five-clique already. Thus the total net cost of the $3h$ purchases over the three colors is at most $2h$.

Let an unprotected label have $h$ positions and $g$ groups. In color $j$, let $t_j$ be its number of matched groups, and $u_j$ the largest unmatched group size or zero if none. The net cost of designated positions for this label is at most

$$
h-u_j-\max(0,t_j-1).
$$

Indeed all matched groups have unit covers containing the label edge, counted only once in the union. Different labels use different edges. We need

$$
\sum_{j=1}^3 \left(u_j+\max(0,t_j-1)\right)\ge 3h-2g.
$$

When $h=g$, every group is a singleton. If $h=1$, exactly two colors omit that group, which suffices. If $t_j<h$ the summand is at least $t_j$. If some $t_j=h$, the three summands are $h-1,1,1$ in some order. In both cases their sum is at least $h$. Otherwise the only possibility in the statement is $h=3$, $g=2$, with group sizes two and one. In the two colors not matching the group of size two we gain two each. In the remaining color either the singleton is unmatched or the two units both pay the label. This gains at least one, for a total of at least five as required.

Thus the sum of net costs for this label over all three covers is at most $2g$. The group count summed over labels is the total number of matches over the three colors. Hence the average payment for designated positions is no more than the two payments saved per matched owner. With the unit, unmatched owner and outside owner purchases this gives the result.
