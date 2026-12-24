# Two shared opposite edges in each demand

Lemma for Tuza issue 343, 24 December 2026. [Independent agent-assisted review](review/review.md) passed. No formal verification or priority claim.

Use the notation, local observations 1–3, and same-tip exclusion of the [pair proof](../../frontiers/transport/proof.md). Fix a maximum packing. Call a position of a chosen type 3 owner **labeled** if its opposite spoke is packed in a four-clique unit and the edge of that unit opposite the spoke belongs to a second unit. Its label is that shared unused edge. This restricts the [previous marks](../../frontiers/transport/triples.md). Two different labeled positions of one owner have different labels by observation 1.

**Lemma.** Both owner edges in a pair demand are labeled, with the same label. Every three-owner demand contains at least two labeled positions. More precisely, use the notation

$$
D=v_0v_1v_2,\qquad X_i=v_jv_kx_i,\qquad P_i=x_i t_i,\qquad Q_{ji}=v_i t_j,\qquad \lbrace i,j,k\rbrace=\lbrace 0,1,2\rbrace,
$$

where $t_i$ is the tip of $X_i$. The demand uses position $v_jv_k$ of $X_i$. When $P_i$ is packed, let $B_i$ be its unit. The tips are distinct. After renumbering, $B_i,B_k$ are four-cliques. Their edges $E_i,E_k$ opposite $P_i,P_k$ satisfy at least one of the following conditions.

1. $E_i=E_k$.
2. $B_j$ is a five-clique. Its packed triangles have a common vertex $c$, with $P_j$ incident to $c$. The two unused edges disjoint from $P_j$ are $E_i,E_k$.
3. $Q_{ji}$ and $Q_{jk}$ are packed in distinct four-cliques with opposite edges $E_i,E_k$, respectively. In this case the two positions of $X_j$ outside $D$ have these two labels.

In particular, with just two packed private spokes $P_i,P_k$, the first and third cases suffice. With fewer than two packed terminal spokes, the third case is impossible. This last test refers to the six $Q_{ji}$ on the demand.

## Proof

The pair assertion is the first exchange of the pair proof. For a triple we seek to replace $X_0,X_1,X_2$ by $D$ and one page $x_j t_j v_i$ per owner $X_j$, where $i\ne j$. Call this choice an arrow $j\to i$. We need to free the three private spokes $P_j$ and three terminal spokes $Q_{ji}$. An arrow assignment is cyclic if every terminal receives just one arrow.

The six owner vertices are distinct by edge-disjointness. Each tip lies outside them, since it has an edge in $R$ to a vertex shared with each other owner. If two tips agree, that tip is adjacent in $R$ to all three terminals and uniqueness on the third owner's terminal pair gives equality of all three tips. Also $v_i t_i$ in $R$ implies equality of all tips by the same uniqueness.

No unit contains two private spokes. Indeed, membership of $x_i,t_j$ in one unit for $i\ne j$ forces $t_i=t_j$ by uniqueness on $x_i,v_k$. Then $x_i x_j$ in $R$ contradicts the same-tip exclusion for the two owners at $v_k$. No unit containing $P_i$ contains a terminal. The only possibility is $v_i$, and then all tips agree. But $v_i x_i$ in $R$ would give the forbidden connector between $X_i,X_j$ at $v_k$.

At distinct terminals the units are separated by observation 1. Units at $v_i$ and units through $P_h$ are separated when $h\ne i$, using $X_h$. To free specified spokes we need change only the units in which they are packed. A private spoke left unused cannot be touched by any other required change, by the exclusions just proved. Terminal spokes left unused must still be avoided by changes through the same terminal.

### All tips equal

Write $t$ for the common tip. Take a cyclic assignment, so the six required spokes are distinct. The required units are distinct by the exclusions above, each contains $t$, and a shared edge between two of them must be incident with $t$.

Each required four-clique can omit $t$. A required five-clique whose two packed triangles share $t$ has no unused edge at $t$, hence no edge shared with any other required unit. It can free its spoke independently. In any other required five-clique there are two unused edges at $t$. Choose one of them to be available for use. Observation 3 frees the required spoke and avoids the other unused edge at $t$, preserving the number of packed triangles.

The choices can be made distinct. First choose in each terminal unit an unused edge at $t$ that the corresponding private unit does not contain. This is possible since those distinct units share at most one edge. Other terminal and private units are separated from that terminal unit. This leaves at most three private units with two-element lists of alternatives. No two lists coincide, since distinct units share at most one edge. Any one, two or three lists therefore have union of size at least their number. Hall's theorem gives distinct choices. This would increase the packing, ruling out equal tips.

### Distinct tips and private choices

For distinct tips, every arrow assignment gives three distinct terminal spokes, even when two arrows end at one terminal. If private units $B_i,B_j$ share an edge, that edge is disjoint from both private spokes. Indeed $B_i$ cannot contain $x_j$ or $t_j$ by the uniqueness argument above, and likewise for $B_j$. If a unit $U$ through $Q_{ji}$ shares an edge with $B_i$, the shared edge is disjoint from both $P_i$ and $Q_{ji}$. In fact $B_i$ contains neither $v_i$ nor $t_j$, and $U$ contains neither $x_i$ nor $t_i$, since $x_i t_j$ and $v_i t_i$ are both excluded in $R$.

Only the unused edges of $B_i$ disjoint from $P_i$ can matter for other changes. Form a list $S_i$ of the following choices.

* In a four-clique there is one such edge. Any new packed triangle avoiding $P_i$ uses this opposite edge.
* In a five-clique with $P_i$ incident to the common vertex of the two packed triangles there are two such edges. Choose one. By observation 3 the unit can avoid the other and $P_i$ together.
* A five-clique with $P_i$ not incident to the common vertex has no such edge. Use a fresh dummy symbol, and free $P_i$. Also use a fresh dummy when $P_i$ was unused.

If the three lists have no distinct representatives, either two singleton lists coincide, giving case 1, or all three lists use only two edges. In the latter case assume no singleton lists coincide. Two two-element lists cannot coincide since distinct units share at most one edge. Thus there are two distinct singleton lists and one two-element list comprising their edges, giving case 2.

Otherwise choose distinct representatives $e_i\in S_i$. Free all three private spokes as above. The only initially unused edge of $B_i$ that can be used in this change and shared with any other required unit is $e_i$.

### Terminal choices

For this choice of representatives, forbid $j\to i$ if $Q_{ji}$ is packed in a four-clique with opposite edge $e_i$. Every nonforbidden single arrow into $i$ is feasible. If its terminal spoke is packed, the corresponding unit can free it and avoid $e_i$ whenever necessary, by observation 3. Unused terminal spokes require no change when there is no other arrow into $i$.

We use the following consequence of observation 2. For a unit $B$ and a vertex $z$ outside $B$, at most one unit through $z$ shares an edge with $B$. Indeed, if such a unit contains $z$ and shares $ab$ with $B$, then $z$ has no neighbors in $R$ in $B$ outside $a,b$. Any other such unit must also contain $z,a,b$, impossible for distinct units. Applying this with $B=B_i,z=v_i$, at most one incoming arrow at $i$ can ever be forbidden, even if we rechoose the representatives. In fact the relevant four-clique is unique, and its shared edge has only one opposite edge.

If either cyclic assignment is allowed, we augment. If both cycles are blocked, take a forbidden arrow from each. Since their targets differ, either they are reciprocal or they have the same source.

First assume no source has two forbidden arrows. For reciprocal arrows $i\to j$ and $j\to i$, observation 2 applied to $B_i$ and the four-clique through $Q_{ji}$ shows $t_i t_j$ is absent from $R$. Send both $i,j$ to $k$ and send $k$ to $i$. The latter arrow is allowed by uniqueness of the forbidden arrow into $i$. There is no forbidden arrow into $k$ since either such arrow would have the same source as one of the reciprocal arrows.

When neither arrow into $k$ is forbidden, no unit contains both $Q_{ik},Q_{jk}$ since $t_i t_j$ is absent. At most one of their packing units can meet $B_k$ in an edge, by the preceding consequence of observation 2. Change this one, if present, to avoid $e_k$ and its required spoke. The other unit can avoid its spoke and any shared edge with the first, as both are incident to $v_k$. If no change must avoid $e_k$, observation 3 suffices. We again augment.

The remaining possibility is a common source $j$, with forbidden arrows $j\to i,j\to k$. Denote the corresponding terminal four-cliques by $U_i,U_k$. These are distinct by terminal separation. Their shared edges with $B_i,B_k$ are $e_i,e_k$ respectively.

If present, $B_j$ shares no edge with $B_i$, since $B_j,U_i$ are distinct units through $t_j$ outside $B_i$, and only $U_i$ can share an edge with $B_i$. Likewise $B_j$ shares no edge with $B_k$. Also $e_k$ cannot occur in $S_i$, since that would give two distinct units $U_i,U_k$ through $t_j$ sharing edges with $B_i$. Likewise $e_i$ cannot occur in $S_k$.

Consequently, if $S_i$ has another choice we can change $e_i$ alone, keeping distinct representatives. This removes $j\to i$ from the forbidden arrows, and no other arrow into $i$ can become forbidden. Analogously for $S_k$. Among all potentially forbidden arrows, at most one source can have two, since there are at most three arrows. Thus the change removes the only possible common-source obstruction, leaving a cyclic or reciprocal augmentation as above. It follows that both lists are singletons. Both private units are four-cliques and case 3 holds.

## A direct payment consequence

Let $a_d$ count chosen owners with exactly $d$ labeled positions, for $0\le d\le 3$. Set $r=\sum_d a_d$. Use the pair prescriptions and unit purchases in the pair proof. When a prescription was arbitrary, choose a labeled position if available, otherwise any position opposite a packed spoke. Every prescribed position needed for a pair is already labeled.

There are at most $a_2+2a_3$ unprescribed labeled positions. Buy all of them to meet every remaining triple. Thus the pair bound gives

$$
\tau(G)\le 2k+m-\lceil r/2\rceil+a_2+2a_3.
$$

In particular $a_0+a_1\ge 2m+a_2+3a_3-1$ suffices for Tuza's inequality. The same restricted positions can be used in the [coupling criterion](../../frontiers/transport/coupling.md). For the two- or three-position constraints after restriction, let $f$ be the minimum number left monochromatic over binary colorings. A coloring and its complement, each repaired on missed constraints, give a sufficient condition $2m+f\le a_0+a_1-a_3+1$. The original number of packed spokes per owner can be three throughout.

## Exact small examples

Each alternative can occur on its own. To check the examples use Python 3.10 or later with the standard library. In this directory run

```sh
python3 examples.py
```

The script constructs the six graphs below and checks that the designated packing is maximum. It enumerates all triangles and solves the packing problem by branching on whether to take one triangle. Taking it removes all triangles sharing one of its edges. Skipping it removes just that triangle. The empty set has packing number zero. Memoization does not change the two branches. The script also reconstructs all units from the packing, identifies the three exceptional owners and their spokes, and checks there is just one demand meeting multiple owners.

Start with the three four-cliques $X_i\cup\lbrace t_i\rbrace$ and pack each $X_i$. To attach a four-clique to a spoke $s$ with opposite edge $ab$, add the complete graph on the endpoints of $s$ and $a,b$, and pack the triangle on $s$ and $a$. Named vertices are fresh unless repeated. In every case attach such a four-clique to $P_0$ with opposite edge $ab$.

1. Attach four-cliques to $P_1,Q_{20}$ with opposite edges $ab,cd$, respectively.
2. Attach a four-clique to $P_1$ with opposite edge $ac$. Add the five-clique on $x_2,t_2,a,b,c$ and pack $x_2 t_2 a,x_2bc$.
3. Attach four-cliques to $P_1,Q_{20},Q_{21}$ with opposite edges $cd,ab,cd$, respectively.

In the second copy of each case, attach one additional four-clique to each still unused spoke with fresh opposite endpoints for each. All nine spokes are now packed. The added four-cliques contribute no new labels.

The expected maximum packing sizes are $6,7,7$ in the first copies and $12,13,12$ in the second copies. In all copies only $P_0,P_1$ supply labeled demand positions. The labels are $ab,ab$ in case 1, $ab,ac$ in case 2 and $ab,cd$ in case 3. The owners have $1,1,0$ labeled positions in the first two cases and $1,1,2$ in case 3. In particular, even with exactly two packed private spokes, one cannot conclude that their units share a common edge.
