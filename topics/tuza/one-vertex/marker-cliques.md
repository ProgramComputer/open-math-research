# A triangle with all three edges unavoidable

Strengthening of [the triangle reduction](markers.md), 26 December 2026. The four-clique analysis in Section 3 incorporates a replacement supplied in independent agent-assisted review. Section 4 uses a separate argument to handle a single tip on the three free bases. No formal verification or priority claim.

## 1. The excluded clique packing

Keep $G,x,z,M,S,F,h$ as in that reduction. Thus $G$ is a first failure of the joint assertion, the link at $x$ after omitting its neighbor $z$ is bipartite, $M$ is a maximum matching in that link and both endpoints of some matching edge see $z$. These endpoints and $z$ form $S$. Put $p_F=\nu(F)=h+1$. We have $\tau(F)=2p_F-2$ and every maximum packing of $F$ uses all three edges of $S$, here called bases.

Here are the four inputs from [the link reduction](markers.md#1-the-necessary-triangle) and the exposure property used there.

1. At least two bases have pages.
2. After deleting a base, no surviving base lies in a four- or five-clique triangle component.
3. Each base is unavoidable in $F$, and deleting any one gives a near-tight graph of packing number $h$.
4. In a four- or five-clique containing $S$, each vertex outside $S$ has at least two edges to $S$ on triangles outside the clique. Indeed it misses $x$ by bipartiteness of the link. Neither it nor the terminals are touched by a deleted matching edge, so these triangles survive.

**Theorem 1.** Every collection of pairwise edge-disjoint four-cliques and five-cliques in $F$ has rank at most $p_F-3$, counting one per four-clique and two per five-clique.

This applies to the distinguished triangle of the link reduction without any condition on the number or deficits of the components left after deleting it. The proof uses the conflict and covering argument of [the covering lemma](clique-cover.md), but the geometry is different. Here every two required edges already meet.

Take a collection of maximum rank $r$ in $F$. Recall that each member is a unit, a triangle outside the units is external, a unit edge in it is a contact and an edge in no unit is free. Two external triangles conflict when they share an edge or use opposite contacts of one four-clique unit. Otherwise they are compatible. A single external triangle or a compatible pair can be packed together with $r$ triangles of the units.

We need the following refinements of Lemma 2 of the covering argument, all with the same budget of at most one edge beyond minimum covers of the units. Let $\mathcal H$ be pairwise conflicting.

* A member with at least two contacts can be used as anchor, paying all of its edges. Only its contact units need be specified. With three contacts this uses no additional payment.
* If some member is entirely free, the family has a common edge or lies in the faces of one four-clique. In the latter case any contact of that clique can be paid in its unit with one additional payment for the opposite edge.
* Suppose $vxy$ in $\mathcal H$ has just one contact $xy$ in a unit $Q$. One may use a chosen minimum cover of $Q$ containing $xy$ and pay at most one additional edge beyond unit minima. The only circumstances in the construction requiring a choice in another unit are described below.

For the last assertion, pay $xy$ in the chosen cover. Any unpaid member uses $vx$ or $vy$. A pair of unpaid members $vxa,vyb$ with $a\ne b$ must conflict through opposite contacts $xa,yb$ of the four-clique $Q$, as the two free edges at $v$ are distinct. Indeed the mixed pairs $va,yb$ and $xa,vb$ cannot be opposite in a four-clique unit. The former would put $vy$ in that unit and the latter would put $vx$ there. The other two spokes $va,vb$ cannot both be free. Otherwise enlarging $Q$ to a five-clique increases its rank by one. For every such pair, pay all of $va,vb$ that lie in units, using minimum covers therein. These choices are independent. Distinct vertices of $Q$ cannot belong to the same other unit with $v$ because each edge is in at most one unit. If each remaining unpaid member uses the same one of $vx,vy$, pay it. Otherwise every remaining pair on the different sides has the same tip by construction. Hence a single additional edge to this tip suffices. In particular any further unit payment prescribed by the construction uses an edge of a member of $\mathcal H$ with two contacts, one of them in $Q$. Also $v$ sees all four vertices of $Q$ whenever such a payment is required.

## 2. The ranks to consider

A triangle **forces** an edge individually if every extension of that triangle by maximum packings in the units uses the edge. For a compatible pair we ask the same question about extensions of both triangles together. Two contacts may force an edge jointly even when neither forces it individually.

The rank is less than $p_F$, since a packing in the units alone can avoid any single edge of $F$. If $r=p_F-1$, every external triangle must force all three bases individually when extended with unit packings. If $S$ belongs to a unit this cannot happen. A single contact can only force itself and possibly its opposite edge in a four-clique.

If $S$ is external, a different external triangle can force at most one base individually. Indeed if a base is forced by the opposite contact in a four-clique, that triangle cannot also use another base. The latter edge and the contact would intersect in a different terminal from the two in the unit, placing the entire $S$ in the unit. Two distinct opposite contacts forcing two different bases are also impossible. Their units would share a terminal and the vertex where the two contacts meet. Thus in this case $S$ would be the only external triangle. Deleting one base then leaves the units of any other bases with pages as clique components, contrary to Proposition 1 of the triangle reduction.

It remains to exclude $r=p_F-2$. Some compatible pair exists by Lemma 2 of the covering argument and $\tau(F)=2r+2$. **Every compatible pair forces all three bases** since every extension by the unit optima is maximum.

## 3. When a unit contains the distinguished triangle

Suppose first a four-clique $Q$ contains $S$, with fourth vertex $d$. This vertex cannot see $x$ in $G$, since otherwise the bipartite link would contain a triangle. Each edge from $d$ to $S$ has exactly the same triangles through it in $G$ and $F$. Indeed neither $d$ nor a terminal is on the removed matching edges. Thus at least two such edges have a triangle outside $Q$ by the clique exposure observation of the triangle reduction.

Write $S=ijk$. An external triangle touching an edge of $Q$ has two vertices there and one outside, called its tip here. Two such triangles cannot have opposite contacts in a different unit, since each outside contact uses a vertex of $Q$ and that different unit meets $Q$ at most once.

Let $X_i$ be the set of tips on $di$ outside $Q$, and define $X_j,X_k$ likewise. At least two sets are nonempty by the exposure argument above. Call a spoke active if its tip set is nonempty. Denote by $\mathcal Z$ the external triangles using no edge of $Q$.

Each $Z\in\mathcal Z$ conflicts with every other external triangle. If a pair including $Z$ were compatible, at most one contact would constrain the face packed in $Q$. One could miss a base in the resulting extension. In detail, with one contact choose a face avoiding it. Such a face uses at most one base unless it is $S$, and there are two faces to choose from. The external triangles use at most one base. Thus the pair cannot force all three. If any $Z$ has at least two contacts, paying its three edges as in Section 1 covers all external triangles at the required saving. Indeed any opposite contact is paid in the same four-clique, whether or not the other triangles conflict with one another. Hence assume each $Z$ has at most one contact.

A triangle on $di$ and a page outside $Q$ on $ij$ must have the same tip. Otherwise they are compatible and the face opposite $i$ omits $ik$ in the extension.

**Case 1.** Suppose there is a page outside $Q$ on some base $ij$, with tip $t$. One of $X_i,X_j$ is nonempty. By the preceding paragraph its only tip is $t$. Then $dt$ exists and $X_i=X_j=\lbrace t\rbrace$. The triangles on $di,dj,ij$ with tip $t$ exclude all of $\mathcal Z$. Indeed a member of $\mathcal Z$ would need conflicts via at least two distinct edges amongst $dt,it,jt$, each directly or via its opposite in another four-clique. Two direct edges would place two vertices of $Q$ on that member. An opposite edge cannot meet a different direct edge, since its unit meets $Q$ only at its own endpoint in $Q$ and the opposite edge avoids $t$. Two opposite edges cannot meet either, since their units already share $t$ and must be distinct.

If another base has an outside page, the same argument forces tip $t$ and $X_k=\lbrace t\rbrace$. All external triangles now have tip $t$. Incident contacts give a shared edge, and disjoint contacts are opposite in $Q$. There is no compatible pair, a contradiction. Otherwise pay $dk,ij$ as the minimum cover of $Q$ and add $dt$. This pays all external triangles.

**Case 2.** Suppose no base has an outside page. The three sets $X_i,X_j,X_k$ are pairwise disjoint, since a common tip would give such a page. First suppose $\mathcal Z$ is empty. With only two active spokes, pay one and its opposite in $Q$ and add the other. With all three active, choose one tip on each. Append these three spoke triangles to $S$ and maximum packings in the other units. A unit meeting $Q$ in a terminal sees at most one contact among the three triangles. A unit meeting it at $d$ sees only contacts at $d$. A four-clique avoids all these by its face opposite $d$, and a five-clique can avoid two. Thus unless some five-clique contains $d$ and all three tips we obtain $r+3$ triangles. If every choice is obstructed, the five-clique is fixed by any one chosen edge from $d$ to a tip. Varying one tip at a time places all three sets in the same four available positions. One set is a singleton. Pay its edge to $d$ in that five-clique, pay a second spoke and its opposite in $Q$, and add the third spoke.

It remains that $\mathcal Z$ is nonempty. Put $m=|X_i|+|X_j|+|X_k|$. Every $Z\in\mathcal Z$ has to conflict with all $m\ge2$ spoke triangles. Their edges outside $Q$ are all distinct. At most one conflict can use an opposite edge, as $Z$ has at most one contact. Hence $Z$ has a vertex of $Q$, and exactly one. There are at most two direct conflicts and $m\le3$.

Suppose there is an opposite conflict. Write $Z=quv$ with $q\in Q$. The opposite contact must be $uv$, since a unit containing a spoke triangle’s outside edge meets $Q$ only at that edge’s endpoint in $Q$. If $uv$ opposes $it$ for $t\in X_i$, then $i$ sees $u,v$ and $q\ne i$ (otherwise $Z$ belongs to that unit). For $q=d$ every direct conflict must be at a tip belonging to $X_i$, by disjointness. This leaves no conflict with a second active spoke. For $q$ another terminal, a direct conflict requires one of $u,v$ to see $d$, which places it in both $X_i$ and $X_q$. Both cases are impossible.

Thus $uv$ opposes $dt$ in a unit on $d,t,u,v$. Then $q$ is a terminal, say $i$, and both $u,v$ lie in $X_i$. A second active spoke forces $t$ to be a tip at a different terminal $j$. Hence $m=3$, $X_i=\lbrace u,v\rbrace$ and $X_j=\lbrace t\rbrace$. Every member of $\mathcal Z$ needs an opposite conflict in this case, and so every one is $iuv$. Pay $di$ and its opposite in $Q$ and the pair $dt,uv$ in the other unit.

Finally, with only direct conflicts one has $m=2$ and two different active spokes, say $di,dj$ with tips $u,v$. The only possible $Z$ is $duv$. Pay $di$ and its opposite in $Q$ and add $dv$. This finishes the four-clique case.

Now suppose $Q$ is a five-clique containing $S$, with further vertices $d,d'$. Again neither sees $x$ and each has outside triangles on at least two spokes to $S$. Pick outside triangles on $di,d'j$ with $i,j$ distinct terminals. Their contacts are disjoint, so they cannot share an edge. As above they cannot use opposite contacts of a further unit. They are compatible, but in $Q$ we can avoid both contacts and $ij$ by taking the complement of the four-cycle $dij d'd$. Thus we can miss $ij$, again impossible.

## 4. When the distinguished triangle is external

**Lemma 2.** Every compatible pair contains $S$ itself.

**Proof.** If neither member were $S$, each could force at most one base individually, as in Section 2. Thus a base $ab$ needs joint forcing. This requires two contacts in its unit $Q$, neither forcing it alone. The third terminal $c$ is outside $Q$.

At least one of the two contacts must contain $a$. Indeed to force $ac$ at least one of the two triangles must use $ac$ or meet its unit in an edge. Each triangle has two vertices in $Q$, and any other unit containing $ac$ intersects $Q$ just at $a$. Likewise at least one of the contacts contains $b$. So they are $ad,bd'$ respectively, since neither is $ab$.

Only the first triangle can now force $ac$, and it can do so only directly. An opposite contact in another four-clique would miss $a$. Likewise the second must contain $bc$. Thus the triangles are $adc,bd'c$. We have $d\ne d'$ by compatibility. This excludes a four-clique unit $Q$ since the contacts are then opposite. In a five-clique take the complement of a four-cycle through $ad,ab,bd'$. This avoids $ab$ in the extension, a contradiction. $\square$

Let $\mathcal H$ consist of all external triangles except $S$. This family is pairwise conflicting by Lemma 2. An external page on a base which is a contact now gives the desired saving. Use the page as anchor in Section 1 and ensure that its base is paid. This covers $\mathcal H$ and $S$ with at most $2r+1$ payments. Hence **every base belonging to a unit has all its pages within that unit**.

Suppose all bases are free. Every page is then external. Pages at distinct tips on distinct bases would be compatible. They share no edge, and opposite contacts in a four-clique would put two distinct terminals in that unit. Since at least two books have pages, all pages must therefore have a common tip $d$. It sees all three terminals $i,j,k$, so the three pages are $dij,dik,djk$.

In fact these are all members of $\mathcal H$. Any further member cannot use a base. To conflict with all three pages it must therefore have edges that equal, or are opposite contacts to, at least two distinct spokes among $di,dj,dk$. Two spokes themselves would make it a page. An opposite contact to $di$ cannot meet another spoke. Its unit meets the four-clique on $d,i,j,k$ just in $d,i$ because every base is free, and the opposite contact avoids $d,i$. Nor can opposite contacts to two different spokes meet. Their units are distinct and already share $d$. Thus no further member exists.

At least one spoke, say $di$, belongs to a unit, since otherwise the four-clique on $d,i,j,k$ would increase the rank. Pay $di$ in that unit and add $jk$. This covers the three pages and $S$ at total cost at most $2r+1$, a contradiction.

Suppose at least two bases are contacts, in distinct units. Consider the possibilities in $\mathcal H$.

* If any member is free of contacts, the family has a common edge or lies in the faces of a four-clique. In either case cover it using at most one prescribed unit payment and one additional edge. A different unit can pay a base of $S$.
* If there is a member with three contacts, or a member with two contacts missing a unit of one of the bases, the first rule of Section 1 pays the member and all its conflicts, with a payment for $S$ still available. In the three-contact case spend the extra edge on any base, even if its unit already has a prescribed minimum cover.
* A member with one contact in a unit $Q$ can be used as the anchor in the last rule of Section 1. If $Q$ is a unit of a base, no further unit choice is required since a vertex seeing all four vertices of $Q$ would give an external page on a contact base. Indeed, write $ab$ for the base in $Q$. The only exception to creating an external page on $ab$ itself would be the third terminal $c$. In that case choose the second contact base, say $ac$ after relabeling. For either other vertex $w$ of $Q$ the triangle $acw$ is an external page, since the two units intersect only in $a$. If $Q$ is not a unit of a base, any further unit choice would give a two-contact member using $Q$, and so missing some unit of a base, already excluded. Thus again a base can be paid separately.

In the only remaining case every member has exactly two contacts, in the same two units of bases. Such a triangle contains their common terminal and has one edge from there into each unit. Since the two contacts meet at that terminal in every member, an opposite conflict is impossible. Two distinct such triangles must therefore share an edge at the terminal. The pairs of other vertices are pairwise intersecting edges of a bipartite graph between the two units outside their intersection. Thus they form a star. One edge pays all of $\mathcal H$ and we can pay $S$ in a unit, the desired contradiction. An empty family requires no extra payment.

## 5. Exactly one base in a unit

Write $ab$ for that base, $Q$ for its unit and $c$ for the third terminal. At least one of the other two books has a page. All pages on $ac,bc$ are external.

Suppose first some such page $acv$ has $v$ in $Q$, so there is also $bcv$. Pay $cv$ if it lies in a unit, with the opposite edge if applicable. If it is free, spend one additional payment on it. Any member of $\mathcal H$ not yet paid must conflict with both $acv$ and $bcv$. It cannot conflict with both via contacts in $Q$, because $av,bv$ are incident, so no one contact can agree with or be opposite to each of them. Thus it uses $ac$ or $bc$.

Every other tip of these two books lies in $Q$. Indeed a page $acw$ at a different tip $w$ has no shared edge with $bcv$, and opposite contacts can only be $aw,bv$ inside $Q$ since $ac,bc$ are free. The symmetric argument applies to $bcw$. Thus if another tip exists then $Q$ is a four-clique and $v,w$ are its two remaining vertices. In this case at least one of $cv,cw$ belongs to a unit, or $Q$ could be enlarged to a five-clique. These edges cannot belong to a common unit since $vw$ is in $Q$. Thus we can pay all these edges with at most one additional payment, and still pay $ab$ in $Q$.

Finally let $acv$ be a page and assume all tips on $ac,bc$ are outside $Q$. The triangle $acv$ has no contact with $Q$. If it has two contacts, use it as anchor and pay $ab$ separately. If it has one contact, use the last rule of Section 1. A required payment in $Q$ would have to use a further edge at the vertex of $acv$ opposite the contact. Only $a$ is in $Q$, so the contact must be $cv$. The required edge $aw$ in $Q$ would go to a vertex $w$ of the unit of $cv$ outside $acv$. Here $w$ cannot be $b$ since the unit of $cv$ would contain the free base $bc$. Then $acw$ has its tip in $Q$, impossible.

If $acv$ has no contacts, all of $\mathcal H$ has a common edge or lies in the faces of one four-clique. A common edge suffices, so consider the latter case. The clique cannot be free by maximality of $r$. It cannot have a contact with $Q$ either. Such a contact would have to join $a$ to the fourth vertex $w$. This vertex cannot be $b$, since $abv$ would then be an external page on the contact base $ab$. Hence once again $w$ would be a tip in $Q$. Therefore we can pay for its faces using one prescribed contact outside $Q$ and one additional edge. In all cases the cost is at most $2r+1$, contrary to $\tau(F)=2r+2$. This proves Theorem 1. $\square$

This leaves open the existence of a required triangle with larger gap between $\nu(F)$ and the rank of a maximum clique collection. The argument does not resolve the general conjecture.


## 6. Consequences for the near-tight residuals

**Corollary 3.** Let $e$ be any of the three bases and put $R=F-e$. No edge in $R$ is unavoidable. Deleting any two further edges leaves an unclassified graph. If two edges together meet every maximum packing of $R$, their deletion leaves a near-tight graph with packing number $h-1$.

**Proof.** A classified subgraph of $F$ of packing number at least $h-1=p_F-2$ would give the forbidden clique collection. Deleting one or two edges of $R$ leaves cover number at least $2h-3$, so its packing number is at least $h-1$. Thus classification is excluded. In the one-edge case the lower bound on the cover number is $2h-2$. The strict bound on the unclassified proper subgraph therefore forces packing number $h$. For a pair meeting all maximum packings the new packing number is exactly $h-1$, forcing cover number $2h-3$ by the same strict bound. $\square$

This recovers for each of three related residuals the two deletion properties that Shi proves for the different residual obtained by deleting one triangle from a first failure. Compare [the near-triangle theorem and following paragraph](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2493-L2574). A remaining issue here too is whether a pair can be unavoidable together while deletion leaves another near-tight residual.
