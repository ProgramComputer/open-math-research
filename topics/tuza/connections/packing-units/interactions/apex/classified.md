# Restoring an arbitrary fan of packed triangles to a classified graph

24 December 2026. Reviewed proof. [Independent review](../apex-review.md). No formal verification or priority claim. [Sources and scope](sources.md).

Let $G$ be finite and simple. Suppose a maximum packing $P$ has a subfamily of $r$ triangles $v a_i b_i$ through the same vertex $v$. Delete the $3r$ edges of these triangles to obtain $R$. Suppose each triangle component of $R$ has support a four- or five-clique. Then $\tau(G)\le 2\nu(G)$. A triangle component uses edge-sharing adjacency. In particular this applies when all exceptional owners share a vertex and the units are edge-disjoint. The argument does not require the deleted triangles to be exceptional, and some remaining cliques may contain $v$.

We use the two-page exchange from [AI Math Experiments, TUZA-18, Appendix B.P](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md#L3148-L3210) as a starting point. A residual clique can obstruct that exchange. We pay for the resulting extra edges in the clique covers.

Call $a_i b_i$ a base and $va_i,vb_i$ its spokes. The bases form a matching. For every prescribed pair of incident edges of a residual clique, there is a maximum packing of that clique avoiding the pair. Choose the opposite face of a four-clique. In a five-clique, for forbidden $01,02$, use $034,123$. A cover costing twice that packing number consists of the edges within the parts of a balanced bipartition. It can include all edges among any specified two vertices in a four-clique or three in a five-clique. The residual packing is maximum in $R$ since the deleted triangles can be appended, so these local packing numbers sum to $|P|-r$.

A base $ab$ is active if some old page $abx$ with $x\ne v$ exists. Both $ax,bx$ are in $R$. For each active base fix one such tip $x$. If a triangle $vaz$ has $az,vz\in R$, then $z=x$. Otherwise replace $vab$ by $vaz,abx$. Every residual clique contains at most one of $v,a,b$. It therefore sees at most two incident edges of these proposed triangles. Repack in the cliques to obtain an augmentation. The same argument applies to $vbz$.

## Initial payments

Budget two edges per deleted triangle in addition to the clique covers. Buy both spokes for each inactive base. Buy the base of each active pair. If two active pairs have each chosen a tip on the other's base, omit one of these pairs from further consideration and buy its two spokes. Such reciprocal pairs are disjoint since each choice determines a single other base. The two remaining payments of the pair of bases suffice for the spokes. The retained partner's tip spoke is among those payments.

For each remaining distinct chosen tip $x$ of a retained base buy $vx$ if it exists and has not already been bought. This covers every restored triangle except possibly $vac$ with $a,c$ on distinct retained bases and $va,vc$ both unpaid. Indeed every restored triangle avoiding $v$ contains a bought base. A triangle using a single restored spoke is covered by the tip observation. For any tip $x$ chosen by $d_x$ retained bases, at least $d_x-1$ payments are still available in its group. If one of the choosing bases financed the second spoke of an omitted partner, that partner contains $x$. At most one such choosing base exists and $vx$ was already paid. Otherwise at most one of the $d_x$ payments was used.

## Where the uncovered cross edges lie

Write $ab,cd$ for the bases of $a,c$ and $x,y$ for their respective chosen tips. In particular $x\ne c$ and $y\ne a$. We claim that some residual clique contains $a,c,x,y$, allowing $x=y$.

First, if both $ac$ and $bd$ exist, no old page of either base can have its tip outside these four vertices. Indeed pack $vac,vbd$ and such a page, say $abz$, in place of $vab,vcd$. Of the required residual edges $ac,bd,az,bz$ any residual clique sees at most two incident edges since it contains at most one endpoint of each base. This is an augmentation. Thus $x=d$ and $y=b$ would be required, contrary to having removed reciprocals. Consequently $bd$ is missing. This also implies $x\ne d$ and $y\ne b$.

If $x=y$, the triangle $acx$ lies in a residual clique. Otherwise try to pack $abx,cdy,vac$. These are edge-disjoint. In the path of required residual edges

$$
b,x,a,c,y,d
$$

a clique sees at most one of $bx,ax$ and at most one of $cy,dy$. If it sees at most one page edge, that edge meets $ac$ whenever both occur in the clique. Hence failure to augment requires a clique containing both tips and one endpoint from each pair. It cannot contain $b,d$ as $bd$ is absent. If it contains $b,c$, then $acx$ is a residual triangle on its edge $cx$, forcing $a$ into the same clique, impossible. Similarly $a,d$ are impossible by $acy$. Thus it contains $a,c,x,y$, as claimed.

## Clique covers

Each possible unpaid cross edge $ac$ now belongs to a unique residual clique. If at most $|Q|-2$ vertices of such a clique $Q$ occur as endpoints of unpaid cross edges in $Q$, a minimum clique cover can pay all of them. Otherwise exactly $|Q|-1$ vertices occur, because a chosen tip in the clique is never an unpaid endpoint. The remaining vertex $x$ must be the chosen tip of every such endpoint, by the claim. Buy one of these endpoint spokes to reduce their number to $|Q|-2$.

For fixed $x$, all such cliques have disjoint sets of these endpoints, since two containing $x$ share no edge. Each needs at least three endpoints and there are at most $2d_x$. The total extra cost is at most $\lfloor 2d_x/3\rfloor\le d_x-1$ for each positive $d_x$. This completes the cover.

## Example separating the hypotheses from earlier work

Take disjoint four-cliques $Q$ and $Q'$ and a triangle $vab$ disjoint from both. Join $a,b$ to one private vertex of $Q$ and to one private vertex of $Q'$, creating two pages on $ab$. Deleting the packed $vab$ leaves the cliques and bare edges on no triangles. No maximum packing has a common vertex, since it needs one face in each separate clique. Deleting $v$ still leaves a two-page book. To preclude any single apex restoring a graph with only clique components, take two copies of this example identifying only $v$. The two books have disjoint vertices, so every single deletion leaves a book. The two-terminal theorem can also be separated by using at least three copies, though this example is covered by simpler decompositions. No claim that it separates from all known graph classes.
