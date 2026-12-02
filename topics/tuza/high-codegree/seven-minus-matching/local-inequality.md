# An elementary proof of the three-role inequality

Fix one center and its exterior graph $P$ on at most five actual vertices. Write $T$ for the set of exterior vertices adjacent to at least one tip, and $U$ for those adjacent to at least two tips. Put $r=|T|$, $s=|U|$, and $R=V(P)\setminus T$. There are at most four contacts, so $r+s\leq4$. Once a spoke in at most one triangle has been reduced, every vertex of $R$ has degree at least two in $P$. The [three roles and the permitted packings and covers](README.md#completing-one-role) allow the following estimates.

Write $a,b,c$ for the costs in roles 0, 1, 2. Leaving exterior spokes unmarked gives $a\leq0$ and $b\leq r$ by selecting no spoke in role 0 and all $T$ spokes in role 1. In role 2 pack one contact triangle per parent, using distinct tips since each tip has at most one parent. Select its tip–parent edge and its parent spoke, giving $c\leq0$.

In a full-star completion the matching $M$ in $P$ produces triangles through the center, and a triangle packing $A$ in $P$ can also be used. Selecting their edges and the spokes to a set $V$ meeting all remaining edges of $P$ costs $|A|+|V|-|M|$. In role 1 we require $T\subseteq V$. In role 2, after packing one contact per parent, subtract $r$ from this cost, require $U\subseteq V$, and avoid $T$ when choosing the endpoints of $M$. Contact triangles at singly contacted parents have already been covered by their tip–parent edges.

For a graph $H$ define

$$
q(H)=\min_A\bigl(|A|+\tau_v(H-E(A))\bigr),
$$

where $A$ ranges over edge-disjoint triangle packings and $\tau_v$ denotes minimum vertex-cover size. With $\mu(H)$ the matching number,

$$
q(H)\leq\mu(H)\quad (|V(H)|\leq4),\qquad q(H)\leq\mu(H)+1\quad (|V(H)|\leq5).
$$

The empty graph gives zero. If the matching number is one, the nonisolated edges form a star or a triangle. Select the star center or pack the triangle. If the matching number is two, a missing edge lets all the vertices except its endpoints cover the graph. In a complete graph on four or five vertices, pack one triangle and select all vertices outside it. These choices give the stated bounds.

**At most one parent.** The initial estimates already give $a+b+c\leq1$.

**Two parents.** We show that $b\leq1$ unless both parents are isolated in $P$. There are at most three vertices in $R$.

| Edges induced by $R$ | Matching and selected spoke endpoints in role 1 |
|---|---|
| No edges | Take $V=T$ and match any edge of $P$ if one exists. |
| One edge | Match that edge and take $V=T$. |
| A path $u,v,w$ | Its leaf $w$ has a neighbor $t\in T$ since $d_P(w)\geq2$. Match $uv,wt$ and take $V=T\cup\{v\}$. |
| A triangle $u,v,w$ | If a parent meets this triangle, name its neighbor $w$ and match $uv$ and that parent edge. If the parents are adjacent, $uv$ and the parent–parent edge also suffice. In both cases take $V=T\cup\{w\}$. |

In each displayed choice with a nonempty matching, $V$ covers every edge outside the matching and $|V|-|M|\leq1$. Whenever a choice is unavailable both parents are isolated. This gives the assertion since $a,c\leq0$.

**Three parents.** Here $s\leq1$. If $|V(P)|\leq4$, then $R$ has at most one vertex. The cover $T$ and a maximum matching give $b\leq3-\mu(P)$. In role 2 pack one contact per parent and take a private triangle packing and cover attaining $q(P)$. Add the vertices of $U$ to the cover as needed. This gives $c\leq-3+q(P)+s$, so $b+c\leq s$.

Otherwise $R=\{u,v\}$. If $uv$ is absent, each of $u,v$ has at least two neighbors in $T$, giving a matching of size two from $R$ to $T$. With the cover $T$ this gives $b\leq1$. If $uv$ is present, put $h=\mu(P[T])$. Match $uv$ and a maximum matching inside $T$, and take the cover $T$. This gives $b\leq2-h$. In role 2 pack one contact per parent and also use the matching edge $uv$. Selecting the two spokes to $R$ covers every edge between $R$ and $T$. Inside $T$ use a private triangle packing and cover of cost $q(P[T])\leq h$, adding $U$ to the cover as needed. This gives $c\leq-3-1+2+h+s=-2+h+s$. All packed edges are disjoint. Thus $b+c\leq s\leq1$.

**Four parents.** Here $U$ is empty and $R$ has at most one vertex. In role 1 choose the cover $T$ and a maximum matching to obtain $b\leq4-\mu(P)$. In role 2 pack the four contacts and use the packing and cover attaining $q(P)$. This gives $c\leq-4+q(P)$. The five-vertex bound yields $b+c\leq1$.

**The exceptional case.** Two isolated parents require at least two contacts each and hence exactly two each. The other active exterior vertices have degree at least two and number at most three, so they are absent or form a detached triangle. In the link of the center take the component on the other two centers, the four tips and the two parents. Select the spokes to the four tips. Match the other two centers to each other and match each parent to one of its tips, choosing the two tips in opposite missing pairs $\{3,4\}$ and $\{5,6\}$. This is possible whether the partition by parents coincides with the partition by missing pairs or crosses it. The remaining two tips lie in opposite pairs and can be matched together. Every link edge disjoint from the four tips is in this perfect matching. Pack its four triangles through the center, select its four matching edges, and mark the center spokes into this component. All triangles on marked spokes are covered by the eight selected edges.

This proves that each site either reduces directly or satisfies $a+b+c\leq1$. The cyclic argument in the [main proof](README.md#why-the-local-costs-suffice) completes the reduction.
