# Two marked pairs cannot share an owner

Use the [owner and page definitions](forest/forest.md) for a maximum triangle packing in a finite simple graph. Let $D$ consist of the edges of the exceptional owners, and put $R=G-D$. Two type 2 owners form a **marked pair** if they meet at a vertex $v$, their page bases are opposite $v$, and two disjoint edges of $R$ join their bases.

**Lemma.** The marked pairs form a matching. This holds before buying any unit covers and without a condition on the intersection graph.

A pair marked by [the demand test](cycle.md) satisfies the definition above. Paying a base through $v$ would leave at most one available spoke of that owner at $v$, precluding two disjoint remaining cross edges. Paying for unit covers can only remove cross edges.

## Proof

We use [the outside-tip claim](forest/deficit.md#a-constraint-at-a-marked-pair) in the following form. If $X=vab$ and $Y=vcd$ form a marked pair with cross edges $ac,bd$ in $R$, and $ab$ has a page with tip outside $X\cup Y$, then there are four-clique units

$$
H=\lbrace a,c,p,q\rbrace,\qquad K=\lbrace b,d,p,q\rbrace
$$

with $p,q$ outside $X\cup Y$. Here and below unions of owners refer to their vertex sets. The proof of the claim through the exclusion of five-clique units uses only the unit properties, the indicated edges in $R$ and the outside page. Its initial repacking for two sets of units without a shared edge needs just the two incident prescribed edges on each side. The forest condition enters later in that proof to rule out other edges of $G$. We need only exclusions in $R$.

Specifically, $ad,bc$ are absent from $R$. For example, $pq$ is unused since the units share it. At least one of $ap,aq$ is packed since the unused edges contain no triangle. Say $ap$ is packed. If $ad$ were in $R$, the triangle $adp$ would lie in a unit. The only unit containing $ap$ is $H$, which omits $d$. The same reasoning with $b$ in place of $a$ excludes $bc$.

Suppose now that $X=vab$ forms marked pairs with $Y=vcd$ and $Z=vef$. Both intersections must be at the same vertex $v$ opposite the base of $X$. The six base endpoints are distinct by edge-disjointness. Choose labels so that $ac,bd,ae,bf$ are the four indicated cross edges of $R$.

Take any page on $ab$. Its tip lies outside at least one of $X\cup Y$ and $X\cup Z$. Interchange $Y,Z$ if necessary and apply the claim to $X,Y$, obtaining $H,K$ above. The vertices $p,q$ are both tips on $ab$. They cannot be $e,f$ together because $pq$ belongs to $R$ and $ef$ does not. Thus $X,Z$ also satisfy the claim, giving units

$$
H'=\lbrace a,e,r,s\rbrace,\qquad K'=\lbrace b,f,r,s\rbrace
$$

with $r,s$ outside $X\cup Z$. The same exclusion gives $af,be\notin E(R)$.

Neither $p$ nor $q$ can be $e$ or $f$, since both tips are adjacent to both $a,b$ in $R$. Similarly neither $r$ nor $s$ is $c$ or $d$. Hence the four units are distinct. The tip pairs can have at most one vertex in common, since otherwise $H,H'$ would share three vertices. Rename the tips so that the only possible coincidence is $p=r$.

Repack $H,K,H',K'$ respectively with the four faces

$$
apq,\qquad bdq,\qquad aes,\qquad brs.
$$

In place of the three exceptional owners take

$$
vac,\qquad vbf,\qquad cdp,\qquad efr.
$$

The first four faces are edge-disjoint. They use none of $ac,bf,cp,dp,er,fr$, the only unit edges needed by the last four triangles. This remains true when $p=r$. The other six edges of the last four triangles lie in $X,Y,Z$ and are distinct. Every used unit edge was originally unused or packed by that unit's removed owner. Thus these eight triangles replace seven without conflict with any unchanged triangle. This contradicts maximal cardinality and proves the lemma.
