# The clique packing gap in the paired remainder

Continuation of [the paired remainder proof](paired-remainders.md) for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No priority or formal verification claim.

## 1. Statement

We use the notation of that proof. In particular $R=G-x-z-M-N$ has $\nu(R)=h$ and $\tau(R)=2h-1$. It has no unavoidable edge and deleting any triangle occurring in a maximum packing leaves an unclassified graph. The two bipartite links $L,H$ share the vertex set $T$ of common neighbors. Their perfect matchings $M,N$ are edge-disjoint. The two side indices give each vertex in $T$ a label in $\lbrace0,1\rbrace^2$, and all four labels occur. Neighbors within $T$ have complementary labels.

**Theorem 1.** Every collection of edge-disjoint four-cliques and five-cliques in $R$ has rank at most $h-2$, counting one per four-clique and two per five-clique.

We first classify the configurations that would attain $h-1$. Every external triangle would lie in a small central graph. Then we examine the two pages supplied by each common neighbor. To prevent these two pages from extending a maximum packing, the central graph has to supply a particular kind of edge for each neighbor. That requirement is incompatible with the four labels.

## 2. The possible central graphs

Take a collection of maximum rank $r$. Call each clique in the collection a unit. Different units meet in at most one vertex. Every cover of $R$ pays at least two edges in a four-clique and four in a five-clique, so $r\le h-1$. Suppose $r=h-1$.

Call triangles outside the units external and call their edges belonging to units contacts. An external triangle has at most one contact per unit. Two external triangles conflict if they share an edge or have opposite contacts in a four-clique unit. Every pair must conflict. Indeed one may pack any pair without a conflict with $r$ further triangles in the units, contradicting $\nu(R)=r+1$. For this use the face opposite the shared endpoint of two incident contacts in a four-clique, and in a five-clique the two triangles complementary to a four-cycle containing the contacts. A single contact can be avoided as well.

The family of external triangles is nonempty. It has no common edge since every maximum packing must use at least one external triangle. We also cannot cover all external triangles by choices of minimum unit covers alone, since $\tau(R)=2r+1$.

**Lemma 2.** The only unclassified triangle component $W$ of $R$ has one of the following descriptions. The only triangles in the component are those of its central graph or of the indicated attached units.

1. A central four-clique on $a,b,c,d$, with a separate unit attached along each of $ab,bc,ca$.
2. A central five-clique with one further unit attached along one edge.
3. A five-clique missing one edge, with no attachments.

An attached unit meets the central graph in just the two ends of its attachment edge. No other units outside these descriptions share edges with the central graphs or the attached units.

**Proof.** First suppose every two external triangles share an edge. A family of triangles with this property and no common edge lies in the four faces of a four-clique $D$. Indeed take two faces on a common edge. A member missing that edge must join their two tips to an endpoint of the edge. These three faces force every further triangle to be a face of the same four-clique.

If one face belongs to a unit $Q$, the other three are external. For a five-clique unit, the three edges of the face and the opposite pair of vertices give a minimum cover meeting all external triangles, impossible. For a four-clique unit $Q$ write its face as $abc$, its fourth vertex as $i$, and the fourth vertex of $D$ as $j$. If a spoke from $j$ to the face belongs to another unit, pay that spoke and its opposite edge in $D$ in the two units. Again these choices cover everything. When none of the three spokes belongs to a unit, $ij$ must be absent. Otherwise $ija$ is another external triangle, outside $D$. This leaves precisely the third description.

We may now assume all faces of $D$ are external. Its contact edges belong to distinct units. Two opposite contact edges are impossible, since we could pay them in their units. If the contacts were all at one vertex then the opposite face would have no contacts. Pack this face with the unit optima, obtaining a maximum packing. Deleting the face would leave only the classified units and unused edges, contrary to Theorem 6 of the paired remainder proof. Thus the contacts are precisely the edges of a triangle. This gives the first description.

Now take two external triangles without a shared edge. They have opposite contacts in a unit $Q$ on $a,b,c,d$. Write the triangles as $abp,cdq$, where the tips lie outside $Q$. Two external triangles touching $Q$ cannot conflict by opposite contacts in any other unit. Both other contacts would have endpoints in $Q$ and the other unit sees at most one vertex of $Q$.

Suppose $p\ne q$. There is no external triangle on any of $ac,ad,bc,bd$. For example one on $ac$ would have to share $ap$ with the first triangle and $cq$ with the second. In particular no outside vertex can be adjacent to vertices on both sides of the partition $ab,cd$ of $Q$.

Any external triangle avoiding $ab,cd$ must now conflict through the spokes of $abp,cdq$. It cannot use a spoke of each since the two triangles are vertex-disjoint. If it uses a spoke of one directly and the opposite of a spoke of the other, their intersection puts one tip into a unit with an endpoint from the other side. That tip is then adjacent to both sides. If it uses two opposite contacts, their intersection is an outside vertex adjacent to both sides as well. These contradictions leave only external triangles on $ab$ or $cd$, paid together by a minimum cover of $Q$.

Thus $p=q$, giving a central five-clique $D$ on $Q$ and $p$. Its six triangles through $p$ are all external. Any external triangle on a contact in $Q$ has tip $p$, since it must conflict with one of these triangles on an incident contact. An external triangle missing all contacts in $Q$ would need to use, directly or by opposite contacts, at least three distinct spokes from $p$ into $Q$ in order to conflict with all six. This is impossible even for two. Two direct spokes already give a contact in $Q$. An opposite contact to one spoke cannot meet another spoke because its unit sees only one vertex of $Q$ and that contact misses $p$. Two such opposites cannot meet since their units already share $p$.

At least one spoke belongs to a unit or we could enlarge $Q$. If at least two do, pay them in their distinct units and the edge joining the other two vertices of $Q$ in $Q$ itself. These payments would cover all external triangles. Hence there is just one attachment, as in the second description.

In every case all remaining units are triangle components by themselves, since the external triangles have been exhausted. The component $W$ is therefore the indicated union. $\square$

## 3. Testing the two pages

For any $t\in T$, let $u,v$ be its partners in $M,N$, respectively. The edges $tu,tv$ are absent from $R$ and $u\ne v$. By Lemma 5 of the paired remainder proof choose pages $tup,tvq$ with distinct tips. Their old edges

$$
tp,up,tq,vq
$$

will be called marks here. No maximum packing of $R$ can avoid all four marks, since appending the pages would give $h+2$ triangles in $R+tu+tv$.

Each of the first two marks has exactly one end in $V(L)$, because $t,u\in V(L)$ and a tip seeing both cannot belong to $L$. Its end in $L$ is $t$ or its partner $u$. Similarly each of the last two marks has exactly one end in $V(H)$.

Let $D$ now denote the full central graph of Lemma 2, on five vertices in cases 2 and 3. From now on take $t$ outside $D$. A clique sees at most one mark per page since their base is absent. Since $t$ is outside, a mark inside $D$ must be $up$ or $vq$.

**Lemma 3.** Every unit not contained in $D$ admits an optimum packing avoiding all its marks.

**Proof.** This holds for five-cliques and for four-cliques unless two opposite contacts occur. Such contacts would have to be $up,vq$, since $tu,tv$ are absent. Then $tpq$ is an old triangle on $pq$ outside the unit. By Lemma 2 this could only be a central triangle, whereas $t$ is outside $D$. $\square$

For each shape we may attain $h$ triangles by combining a maximum packing of $D$ with individual optimum packings of all its attachments and of the remaining units, provided the attachment edges used in $D$ are avoided by their own units. Indeed in case 1 the central clique contributes one in addition to $r$. In cases 2 and 3 it contributes two instead of the one from its four-clique unit. We must show that these choices can avoid the marks for some label.

**Lemma 4.** The two five-vertex cases are impossible.

**Proof.** In either case some $t\in T$ lies outside $D$, since $|T|\ge 4$ and each link meets $D$ in at most three vertices by bipartiteness. Fix such $t$.

First take case 3 with $i,j$ nonadjacent and $a,b,c$ the remaining vertices. We seek two edge-disjoint triangles in $D$. Use $i$ with a pair of $a,b,c$, and $j$ with a different pair. This avoids any single mark by choosing both pairs different from a forbidden core edge, or by avoiding a forbidden endpoint for the corresponding tip. If there are two marks they must be $up,vq$. Their tips $p,q$ are nonadjacent, since $tpq$ would otherwise be a triangle outside $D$ on its edge $pq$. Thus $p,q$ are $i,j$ in some order and $u,v$ are distinct vertices of $a,b,c$. Use $p$ with the pair omitting $u$ and $q$ with the pair omitting $v$. Lemma 3 completes a maximum packing avoiding every mark, a contradiction.

In case 2 let $ij$ be the attachment edge. A maximum packing in $D$ can avoid both $ij$ and the marks in $D$ unless the latter include two edges different from $ij$. In that remaining case the edges are $up,vq$ and $p,q$ lie in $D$. The triangle $tpq$ is outside $D$, so $pq=ij$ by the description of the triangles. The four vertices $u,p,q,v$ are distinct since $tu,tv$ are absent and the two partners and two tips are distinct within their pairs. Thus $up,pq,qv$ lie in a four-cycle. Its complement gives the required packing of $D$. Lemma 3 supplies the other packings. This contradicts the blocking property again. $\square$

## 4. Which central edges must be used?

We are left with the central four-clique $D$ on $a,b,c,d$ with attachments at $ab,bc,ca$. Write $U_e$ for the attached unit at each of these edges $e$.

**Lemma 5.** For every $t\in T$ outside $D$, the marks include an edge of $D$ incident to $d$.

**Proof.** Suppose no such mark occurs. Each of the three faces of $D$ containing $d$ has one attachment edge $e$. Call $e$ unavailable if it is itself marked or $U_e$ cannot avoid $e$ together with its marks. All three must be unavailable, since otherwise a face at $d$ extends to a maximum packing avoiding the marks by Lemma 3.

An unavailable edge needs at least one mark in its unit. With just one mark there, the mark must be $e$ itself or its opposite in a four-clique. Since we have four marks, at least two of the three units have just one each. Such single marks in distinct units cannot come from the same page. To meet, they would have to use the shared vertex of the two attachment edges, so each would have to be its attachment edge itself. But the page would then lie in $D$, although $t$ is outside it.

Consequently the distribution has to be $2,1,1$. Each page contributes one mark in the double unit and one in its own single unit. The single mark must meet the double unit, so it is again its attachment edge itself. If the double unit is at $ab$, the single marks are thus $ac,bc$ in some order. They are $up,vq$, as $t$ is outside $D$. The other two marks $tp,tq$ lie in $U_{ab}$, so $p,q$ are $a,b$ in some order. This forces $u=v=c$, impossible. $\square$

## 5. Counting the labels

Let $S=V(D)\cap T$. The central edge at $d$ in Lemma 5 is $up$ or $vq$. Thus a label of a common vertex outside $D$ must come through its matching partner in $D$. A common vertex of $D$ can supply only the complement of its own label in this way. An exclusive vertex can supply at most the single label of its matching partner in its link, and a vertex outside both links supplies none.

If $|S|=2$, no other vertex of $D$ is in a link. The two labels at $S$ are complementary. This is impossible as all four labels occur. More than two common vertices in $D$ are impossible by bipartiteness.

If $S$ is empty, four labels require all four vertices of $D$ to be exclusive and supplying different vertices of $T$. Each link then contains two vertices of $D$. The other exclusive vertex in the same link as $d$ cannot supply a mark incident to $d$, since the mark would have both ends in that link. This excludes the case.

Let $S=\lbrace a\rbrace$ after relabeling, unless $S=\lbrace d\rbrace$. In the latter case the only possible partner supplying a mark at $d$ is $d$ itself, since $d$ belongs to both links. This gives only its own label and the complement.

Suppose $d$ is exclusive to $L$, the other orientation being symmetric. At most one other vertex of $D$ besides $a$ belongs to a link, say $b$ exclusive to $H$. If $b$ supplies a mark it must be $bd$ in a page $tbd$. Then $t$ sees $b$ in $H$ and $d$ in $L$, as $a$ does. Hence $t$ has the label of $a$. The labels supplied by $a,d$ together with this one number at most three.

Finally let $d$ lie outside both links. Four labels now require $b,c$ exclusive to $L,H$ respectively and both supplying marks. Take the vertex $t$ supplied by $b$, so that $u=b,p=d$. Consider the central face $acd$. Its two edges at $d$ are unmarked. Indeed $bd$ and $td$ are the first page's marks, and the second page cannot use $d$ since $d$ is outside $H$ and $q\ne d$. The unit $U_{ac}$ sees none of $bd,td$ because $d$ is outside it. Hence its only possible mark is from the second page. Such a mark has exactly one end in $H$, whereas $ac$ has both ends in $H$ and its possible opposite in a four-clique has neither. The edge $ac$ is therefore available. This final contradiction proves Theorem 1. $\square$

## 6. Two-edge deletions

**Corollary 6.** Deleting any two edges of $R$ leaves an unclassified graph. If two edges together meet every maximum packing of $R$, deleting them leaves a near-tight graph of packing number $h-1$.

**Proof.** The cover number after two deletions is at least $2h-3$, so the packing number is at least $h-1$. Classification would give a clique collection of that rank, contrary to Theorem 1. If the pair meets every maximum packing, the new packing number is exactly $h-1$, and nonclassification gives covering number at most $2h-3$. $\square$

This recovers for a different remainder the two-deletion conclusions from [Shi's near-triangle theorem](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2493-L2574). The obstruction of another near-tight graph after deleting a pair remains possible.
