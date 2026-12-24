# One common vertex with overlapping residual cliques

24 December 2026. Reviewed argument. [Independent review](../apex-review.md). No formal verification or priority claim. This strengthens [the edge-disjoint case](classified.md). [Sources](sources.md).

Let $G$ be finite and simple and $P$ a maximum packing of edge-disjoint triangles. Use the [units](../../units.md) of $P$. A four-clique with one packed face and three unused edges, or a five-clique with two packed faces and four unused edges, is a unit. A packed face outside all units is exceptional. Suppose every exceptional face contains one common vertex $v$. Write the $r$ exceptional faces as $v a_i b_i$. Their bases $a_i b_i$ are pairwise vertex-disjoint. Delete the $3r$ exceptional edges to obtain $R$. Each triangle of $R$ lies in a unit. Different units share only unused edges and meet in at most two vertices. Two units sharing an edge have no edge of $R$ between vertices private to each, as proved in the [tip lemma](../../path.md).

Call a base $ab$ active if there is an old page $abx$, $x\ne v$. Both $ax,bx$ belong to $R$. A relevant unit is one meeting an endpoint of an active base.

**Theorem.** If each relevant unit shares at most one distinct edge with the other relevant units, then $\tau(G)\le2\nu(G)$. There is no bound on the number of units per shared edge, nor on intersections with irrelevant units.

The [two-page exchange in AI Math Experiments, TUZA-18](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md#L3148-L3210) motivates the proof. We first choose some clique covers. Whenever two pages and a triangle through $v$ cannot be packed together with the old clique packings, the obstruction pays for the cross edge through a remaining clique cover.

## Covers, page choices and initial payments

Pay for both $v$-spokes of each inactive base. Cover all irrelevant units at cost twice their number of packed faces. Their packed faces stay unchanged throughout. We will only use residual edges touching active endpoints in the packing exchanges. No repacking in a relevant unit can conflict with an unchanged packed face, since common edges are unused.

Relevant units sharing an edge $ht$ form a group. Different groups are edge-disjoint by hypothesis. A relevant unit in no group is called isolated. In each grouped unit pay all edges internal to the two parts $\lbrace h,t\rbrace$ and $Q\setminus\lbrace h,t\rbrace$. This covers every triangle of the unit at cost twice its number of packed faces. The common edge is paid repeatedly, saving one or more payments per group. Hold back at least one saving per group. Postpone the covers of isolated units.

If all the old pages of a base have already been covered, pay its two $v$-spokes and set it aside. For each other active base $ab$ choose an uncovered old page $abx$, with chosen tip $x$. Buy the base $ab$. For any restored triangle $vaz$ with $az,vz$ in $R$, the [tip lemma](../../path.md) implies $z=x$, and similarly at $b$.

If two bases have each chosen a tip on the other, omit one from the list and buy its two $v$-spokes, using the two remaining payments of the pair of bases. The pairs are disjoint because each base made one choice. The retained partner's tip spoke is now paid. For each distinct tip $x$ of a retained base, buy $vx$ if it exists and has not already been bought. If $d_x$ retained bases chose $x$, there are at least $d_x-1$ payments left in that group of bases. At most one of the $d_x$ payment slots could have financed a spoke of an omitted partner because that partner contains $x$. In that case $vx$ has already been paid.

Finally, in each group sharing $ht$, if one of $h,t$ is a chosen tip of a retained base, pay both $vh,vt$ when present. At most one new payment is needed, from the held saving. No chosen page edge belongs to a paid part of a grouped unit, since these covers preceded the page choices. The new spoke payments do not touch any chosen old page.

Any still uncovered restored triangle has the form $vac$ with unpaid spokes, where $a,c$ belong to distinct retained bases $ab,cd$. Their tips $x,y$ satisfy $x\ne c$, $y\ne a$. Each of $ax,bx,cy,dy,ac$ lies in at most one relevant unit because shared edges were bought. Whenever one lies in a grouped unit it crosses the two parts of its split.

## Repacking rules

A unit can avoid two incident edges with its original packing size. Use the face omitting the common endpoint on four vertices, or pack $034,123$ to avoid $01,02$ on five. In a group, any unit assigned a single crossing edge can avoid that edge together with the shared edge $ht$. All units of the group can therefore be repacked simultaneously if at most one needs to use $ht$. A unit with no assignments can keep its initial packing.

## A second disjoint cross edge is impossible

Suppose $bd$ is present. At least one of $x,y$ lies outside the four vertices, by removal of reciprocal choices. By symmetry let this be $x$. Replace $vab,vcd$ by $vac,vbd,abx$. The four required residual edges are $ac,bd,ax,bx$. Each relevant unit sees at most two incident edges. Only $bd$ could already have been bought or lie in several units.

If a group contains no $ac$, all its units can avoid $ht$ except possibly the one containing $bd$. If $bd=ht$, every unit can avoid it, since each has at most one more assignment and that crosses the split. These claims use that $ax,bx$ cannot lie in the same unit.

Now let $Q$ in a group contain $ac$. No other member contains $ac$. The only possible second assignment there is $ax$. If $ax$ is absent from $Q$, the unit can avoid $ht$ alongside $ac$. If $ax$ lies in $Q$, both assignments cross the split. The vertex $a$ cannot be private to $Q$, for then $c,x$ would be the endpoints of $ht$ and $vc$ would already have been bought. Thus $a$ is shared, and no member of this group contains $b$. In particular $bd,bx$ are absent there. Hence $Q$ can be the sole unit using $ht$.

These choices always permit the replacement and give an augmentation. Thus $bd$ is missing. This also rules out $x=d$ and $y=b$.

## Paying all remaining crosses

For every unpaid cross $ac$ we show that an isolated unit contains $a,c,x,y$, allowing $x=y$.

If $x=y$, the triangle $acx$ is contained in a unit. It cannot be grouped, since all its three edges would cross the same bipartition.

Suppose the tips are distinct. Try replacing $vab,vcd$ by $abx,cdy,vac$. These are edge-disjoint. The required residual edges are the path $b,x,a,c,y,d$. If no unit contains an edge from each of the two pages, all assigned sets have at most one edge except possibly the unit containing $ac$, which can also contain an incident page edge. The repacking rules would allow the augmentation. Thus a unit $Q$ contains $x,y$ and one endpoint from each base.

The endpoints cannot be $b,d$. If they are $b,c$, then $acx$ is a residual triangle on $cx$ in another relevant unit, since $a,b$ cannot lie in the same unit. Therefore $cx$ is a shared edge and $vc$ has been paid because $x$ is a chosen tip. Similarly $a,d$ would force $va$ to be paid using $acy$. So $Q$ contains $a,c,x,y$.

If $Q$ belongs to a group sharing $ht$, one of $a,c$ is shared and the other private since $ac$ crosses the split. The tip of the private endpoint is shared too, since its page edge crosses the split. The shared endpoint's spoke would therefore be paid. Thus $Q$ is isolated.

Each isolated unit $Q$ can pay all edges among up to $|Q|-2$ vertices as part of its balanced split cover. If more vertices occur as endpoints of unpaid cross edges there, exactly $|Q|-1$ do so. The remaining vertex $x$ must be the chosen tip of every such endpoint, by the result just proved. Buy one of those endpoints' $v$-spokes to reduce their number by one. For fixed $x$ the endpoint sets in such isolated units are disjoint, since they cannot share another vertex in addition to $x$. Each set has at least three endpoints and their union has at most $2d_x$. This costs at most $\lfloor 2d_x/3\rfloor\le d_x-1$ per positive multiplicity, within the remaining payments. The clique covers and the two payments per exceptional face therefore suffice.

## Limits

The missing general case has a relevant unit sharing two or more distinct edges with relevant neighbors. The split assigning a distinct pair to each shared edge is not available in a four-clique whose two shared edges are incident. A root obstruction is that avoiding the second shared edge and an opposite page edge can be impossible even in a single four-clique. This is a limitation of the proof.

## Three exceptional owners through one vertex with arbitrary unit intersections

For $r\ge2$ any choice of minimum unit covers with at least $r-2$ duplicate payments suffices, even without a common vertex. Buy all three edges on each of $r-2$ exceptional owners. For the last two use [the four extra payments](../../two.md) relative to the original $R$. Count only crosses whose third edge belongs to $R$. Every restored triangle avoiding the fully paid owners is in those two owners' families or crosses. The cost is at most

$$
2(|P|-r)-(r-2)+3(r-2)+4=2|P|.
$$

Consequently the one-apex claim holds for all $r\le3$. For $r=3$ with any shared unit edge, minimum covers in its two units can both buy it and supply the required saving. If no units share an edge use [the classified case](classified.md). For $r\le2$ the previous arguments apply.
