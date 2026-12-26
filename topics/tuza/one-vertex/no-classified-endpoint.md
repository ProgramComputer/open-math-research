# No classified remainder from the endpoint test

Proposed continuation of [the weak endpoint theorem](weak-endpoint.md), 26 December 2026. Let $W$ be a smallest exceptional graph as there, put $h=\nu(W)$ and let $v$ be any vertex.

**Theorem 1.** Suppose a nonempty matching $M$ of the link at $v$ has size $m$ and the remaining link edges touching $X=V(M)$ have a vertex cover $C$ of size at most $m$. Then $|C|=m$ and

$$
B=W-M-\lbrace vx:x\in X\rbrace
$$

is near-tight of packing number $h-m$. This does not impose any restriction on triangles in the link.

The difficulty is that a classified remainder would give one spare payment. We use the five-clique exposure result to force one of two alternatives. Either two matching payments can be omitted at once, or four matching edges interact in a cycle which permits a larger packing.

## 1. The spare payment

By the weak endpoint theorem and its pricing argument, $|C|=m$, $\nu(B)=h-m$, and $B$ is near-tight or classified. Suppose it is classified. As in that proof, call an edge free if it is in no triangle of $B$. For $xx'\in M$ call $xx'p$ with $p\ne v$ an option, free if $xp,x'p$ are free. Every matching edge has an option by [the triangle deficit theorem](triangle-deficit.md).

Call a member of $M$ covered if it has an endpoint in $C$. A minimum cover of $B$, together with $M$ and the spokes to $C$, costs $2h$. Consequently no minimum cover of $B$ can hit every option for each of two distinct covered members. We could otherwise omit both members for a cover of $W$ of size $2h-2$.

Take a unit $U$ of $B$. At least one exists, by Lemma 2 of the weak endpoint proof. The unit cannot contain $v$ since all its exposures would touch $v$, whereas its unexposed edges must form a matching by the triangle deficit theorem and [the five-clique exposure theorem](five-exposure.md).

Put $A=V(U)\cap N_W(v)$ and $t=|A|$. At most one member of $A$ is unmatched, since two would form a triangle at $v$ surviving in $B$. All but at most one belong to $C$.

A new exposure off the edges internal to $A$ must have the form $xd$ with $x\in A$ matched to $x'$ and $d\in U-A$ seeing $x'$ in $B$. Each matched vertex can supply at most one such exposure, since $x'$ is outside $U$ and sees at most one vertex of $U$ in $B$. Thus $t\ge3$ for a four-clique and $t\ge4$ for a five-clique, as the unexposed edges must form a matching.

## 2. A vertex of the unit outside the link

Suppose $U-A=\lbrace d\rbrace$. Call $x\in A$ active if $xd$ is exposed. At least $t-1$ vertices are active. For each active $x$, its mate $x'$ gives the option $xx'd$. The old edge $x'd$ belongs to a different unit $V$. Indeed it cannot be free since it has at most one lost triangle, through $xx'$, as $d$ is outside the link.

**Lemma 2.** Every vertex of $A$ is matched, and its matching edge has just one option. This option uses an edge of $U$.

**Proof.** Take $z\in A$ and a different active vertex $x$, available since there are at least two. If $z$ is unmatched, replace $vxx'$ by $xx'd,vxz$. We may avoid $xd,xz$ simultaneously in $U$ and $x'd$ in $V$. The spoke $vz$ belongs to no unit. This gives a packing of size $h+1$.

Let $zz'$ be the matching edge. Suppose $zz'p$ is an option with $p$ outside $U$. Its marks $zp,z'p$ cannot belong to $V$. Indeed the two units already meet at $d$, so $z$ lies outside $V$ with its unique neighbor $d$ in that unit. In particular $p$ is not in $V$. Also $p\ne x'$. Thus the triangles

$$
xx'd,\qquad zz'p,\qquad vxz
$$

are edge-disjoint, and can replace the two matching triangles at $v$. Avoid $xd,xz$ in $U$, $x'd$ in $V$, and the marks of the option in the other units. Each such unit sees at most one mark since $zz'$ is missing in $B$. This gives another augmentation. Consequently the option must have its tip in $U$. There is just one such tip since $z'$ is outside $U$ and sees at most one vertex in it. $\square$

Now choose any active $x$ in $C$, and a different $z$ in $A\cap C$. In a minimum cover of $B$ pay $x'd$ in $V$ and the edge of $U$ on the sole option for $zz'$. This omits two matching payments as forbidden in Section 1.

## 3. A four-clique entirely in the link

Suppose $U=A$ has order four. In $W$, adjoining $v$ gives a five-clique. At least four of the six edges in $U$ are exposed **outside that five-clique**, since the unexposed edges form a matching. Each such exposure must arise through a matching edge $xx'$ with $x\in U$, and each $x'$ sees at most one vertex $p_x$ of $U$ in $B$. Thus all four vertices are matched and each provides a distinct exposed edge $xp_x$. These four edges form a four-cycle, since the two other edges form a matching. Each vertex directs its own supplied edge along this cycle, and the four distinct directions must orient it cyclically.

Replace the four triangles through $v$ on the matching edges by the four options $xx'p_x$ and the two triangles through $v$ on the two diagonals of the cycle. Their edges are disjoint by the cyclic orientation. In particular the four old edges $x'p_x$ have distinct ends in $U$ and outside it. Every other unit sees at most one, since it meets $U$ in at most one vertex. We may therefore pack both additional triangles at the cost of dropping only the one triangle inside $U$, giving $h+1$ triangles.

## 4. Only five-cliques remain

Every remaining unit is now a five-clique entirely inside the link. If two covered matching edges lacked free options, in each unit choose a minimum cover containing all marks from these two families. Each family uses at most one edge of any unit, since two neighbors of a missing endpoint would bring it into the unit. Any two edges in a five-clique can be included together in a minimum cover. This would save two payments. Thus at most one covered matching edge has no free option.

Fix a remaining unit. At least four of its vertices are in $C$ and at most one is unmatched. If some vertex $z$ is unmatched, take a different vertex $x$ whose matching edge has a free option. Replace its matching triangle by this option and $vxz$, avoiding $xz$ in the unit. The spoke $vz$ is in no unit, so we have an augmentation.

Thus all five vertices are matched. Choose a free option at each of at least three covered ones. For any two of them at $x,y$, the options must conflict. Otherwise we could use both along with $vxy$ and a packing avoiding $xy$, as in Section 2 of [the weak endpoint proof](weak-endpoint.md). A given free option cannot conflict with both others, as its tip would have to be an endpoint of both other matching edges. This final contradiction proves Theorem 1. $\square$
