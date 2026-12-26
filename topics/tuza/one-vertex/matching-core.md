# A matching reduction inside nonbipartite links

Proposed extension of [the near-tight core reduction](bipartite-core.md) and [the link component version](cycles.md), 26 December 2026. No formal verification claim. As there, assume the joint assertion of Shi on all subgraphs of $W$. An exceptional graph here is near-tight with $r\le\nu-2$ whose unique unclassified triangle component is not a five-wheel.

## 1. The criterion

Use $\beta$ for ordinary vertex cover number and $\mu$ for matching number. Let $J$ be a connected component of the link of $y$ on vertex set $A$. We allow $J$ to have several odd cycles. As in [Puleo’s weak König–Egerváry condition](https://arxiv.org/pdf/1308.2211v3#page=9) (Definitions 4.1–4.2 and Lemma 4.4), the cover price we need is the price **after** deleting a matching. The extra requirement below ensures that when this price is sharp, each paid matching edge needs a triangle off $y$ to justify its payment.

**Theorem 1.** Suppose $W$ is exceptional. Let $J$ be triangle-free and let $M$ be a maximum matching of $J$ of size $m\ge2$ such that $K=J-M$ is bipartite. Suppose also that if $\mu(K)=m$, then for every $i\in M$ some minimum vertex cover of $K$ contains an endpoint of $i$. Then $\mu(K)=m$ and the graph

$$
B=W-\lbrace ya:a\in A\rbrace-M
$$

is exceptional with $\nu(B)=\nu(W)-m$.

For example, **if $M$ is perfect, the extra cover condition is automatic**. When $K$ has a perfect matching, either bipartition side is a minimum cover. Use [the bipartite component reduction](cycles.md) when the matching consists of a single edge. Thus a smallest exceptional graph has no triangle-free link component admitting a perfect matching whose deletion makes it bipartite. This includes every triangle-free cubic component with a proper three-edge-coloring. Indeed any color class is a perfect matching and the other two form a union of even cycles.

The point of allowing this generality is that the second matching of the link may be much worse behaved than the first. It need not even leave a graph satisfying König’s equality. The [independent review](link-review.md#readability) gives an example on nine vertices. We will only use that it can be chosen to avoid prescribed payments of a minimum cover of $B$.

## 2. When the smaller graph is classified

**Proof of Theorem 1.** Let $h=\nu(W)$. Use the options and marks of Section 2 of the core reduction. In particular an option at $ab\in M$ is a triangle $abp$ off $y$. Its tip $p$ lies outside $A$ and its marks $ap,bp$ belong to $B$. The two clique rules apply because $J$ is triangle-free. Pack $M$ at $y$. For covers pay the edges of $M$ and the spokes from $y$ to a minimum vertex cover $C$ of $K$. Therefore

$$
\nu(B)\le h-m,\qquad
2h-1\le\tau(B)+m+\mu(K)\le 2(h-m)+m+\mu(K).
$$

Hence $\nu(B)=h-m$ and $\mu(K)\ge m-1$.

Suppose first $\mu(K)=m-1$. Then $B$ is classified and all payments in the extension are necessary. Write $I_0\subset M$ for the members with no option, and call an option free if its marks lie on no triangle of $B$. Every member of $M$ touched by $C$ must have a free option, or its payment could be omitted by the first clique rule.

Every edge of $K$ touches a member of $I_0$. In fact orient it from its covered endpoint. If that endpoint is unmatched by $M$, the other endpoint belongs to an edge of $M$ by maximality. That member has no option since otherwise we can use the option and the oriented edge at $y$ in place of one packed triangle, by the second clique rule. If the covered endpoint is matched, its member has a free option. The other endpoint cannot be unmatched by the same replacement. Its member has no option either, since otherwise replace two packed triangles by the free option, that other option and the oriented edge at $y$. This is again the second clique rule since the free marks require no avoidance.

Now fix $v\in C$, possible since $m\ge2$. None of $C$ lies on a member of $I_0$. Each neighbor of $v$ in $K$ lies on one, and they lie on distinct members by triangle-freeness of $J$. Choose one endpoint on each member of $I_0$ to include all these neighbors. Cover $W$ by the same minimum cover of $B$, the spokes to $C-\lbrace v\rbrace$ and these chosen endpoints, and the matching edges in $M\setminus I_0$. This saves one payment, impossible.

Thus $\mu(K)=m$. If $B$ is classified, use a matching of size $m$ in $K$ at $y$ with any option of $M$ and a full packing of $B$, as permitted by the second rule. Since this is impossible, there are no options.

For $m\ge3$ we have $\beta(J)\le2m-2$. Indeed in each matching edge choose one endpoint with no unmatched neighbor. This exists by triangle-freeness and exclusion of a three-edge augmenting path. Two of the chosen endpoints are nonadjacent, again by triangle-freeness. Delete these two from the set of matched vertices to obtain the required cover. Thus the minimum cover of $B$ with at most $2m-2$ spokes covers $W$, a contradiction.

If $m=2$, the same conclusion holds for bipartite $J$. A nonbipartite $J$ must be the five-cycle itself, by the matching number and triangle-freeness as in Lemma 2 of [the elimination proof](near-elimination.md). As in [the odd-cycle argument](cycles.md), any edge of $K$ lying in a unit of $B$ could be paid there, leaving only two spokes to buy. Otherwise the five-wheel is a whole component and the other components are classified. Both alternatives are impossible.

## 3. The second matching

We have proved $B$ is near-tight. For every minimum cover $C_B$ of $B$ we have the following two properties.

1. Every $i\in M$ has an option with both marks outside $C_B$. Otherwise take the minimum cover of $K$ touching $i$ and omit $i$ from the payments.
2. The graph $K-C_B$ has a matching $N$ of size $m$. Otherwise it has a vertex cover of size less than $m$ by bipartiteness, saving a spoke.

For any matching $N$ of size $m$ in $K$, no maximum packing of $B$ can avoid $N$ and the marks of even one option on $M$, by appending that option and the triangles on $N$ at $y$. Only edges of $N$ on triangles of $B$ matter in this packing test. In particular edges of $N$ off the triangle support may be ignored.

## 4. An unavoidable edge

Suppose $g$ is unavoidable in $B$ and put $F=B-g$. By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $F$ is classified and there is a free page $P$ through $g$, meaning its two remaining edges lie on no triangle of $F$. Each unit sees at most one edge over all the pages of $g$.

Suppose a matching $N$ of size $m$ in $K$ avoids $P$. For each $i\in M$, every option at $i$ must share an edge with $P$. Otherwise pack $P$ and full unit packings avoiding $N$ and this option's marks, contrary to the packing test. Since each member of $M$ has an option, $P$ contains at least $m$ vertices of $A$. It contains at most two, so $m=2$ and there are exactly two. Each is an endpoint of a different member of $M$, and the third vertex of $P$ must be the tip of every option. The two sides of $P$ going to this tip are thus necessary marks for the corresponding members. Neither can be $g$ since a minimum cover of $B$ may pay $g$. Thus $g$ is the edge between the two vertices in $A$.

It follows that every free page of $g$ can be avoided by a matching of size $m$ in $K$, using property 2 with a minimum cover paying $g$. Indeed such pages have no other edge of $J$. Their third vertices must be the same tip by the preceding argument. For this unique free page, either necessary mark can replace $g$ in a minimum cover of $B$ by absorbing all other pages in minimum unit covers. This contradicts property 1.

We may therefore suppose every matching of size $m$ in $K$ meets every free page. Each such page contains exactly one edge of $K$, forced in every matching. It cannot be $g$ by property 2. The edge $g$ now has exactly one endpoint in $A$, so these forced edges share that endpoint. A matching can use only one, giving a unique free page. Pay its forced edge and absorb the other pages in minimum unit covers. Again property 2 fails.

## 5. Clique rank one short

Suppose $r(B)=\nu(B)-1$. Choose the minimum cover of $B$ described in Lemma 5 of the core reduction and take $N$ by property 2. These cover choices use only triangle-freeness of $J$ and the list of shapes for $B$. Let $N'$ be the subset of $N$ lying on triangles of $B$. The choices there show $|N'|\le1$.

For the five-clique missing an edge, $N'$ is empty. Choose a member of $M$ other than the missing edge, possible since $m\ge2$. An option there has at most one mark in the five-vertex shape. Such a mark can always be avoided. Use each of the two nonadjacent vertices with a different pair of the three core vertices, choosing the pairs to avoid the specified mark. The isolated units allow avoidance by the second clique rule. This violates the packing test.

For the remaining shapes write $D$ for the central clique with units attached along a nonempty family of pairwise intersecting edges. If $N'=\lbrace f\rbrace$, take a member $e$ of $M$ touching $f$, possible by maximality. The last three cases of Lemma 5 apply to $e,f$ exactly as written. Their other endpoints are nonadjacent by triangle-freeness of $J$. They produce a maximum packing avoiding $f$ and the marks of an option on $e$.

If $N'$ is empty, take any option $abp$ on $M$. If a mark belongs to $D$, avoid it there. Any mark in an attachment must then touch its attachment edge at $p$, and so can be avoided along with this edge. If no mark belongs to $D$, we may have to avoid an attachment edge for each marked unit. All attachment edges meet pairwise, so we may avoid the at most two required edges simultaneously. The individual units can now avoid their marks and all the edges used by $D$. This again violates the packing test.

## 6. A five-wheel

Finally suppose the unclassified component of $B$ is a five-wheel $D$. As in Lemma 6 of the core reduction choose the cover paying every edge of $J$ in an isolated unit, and choose $N$ by property 2. Thus $N'$ consists of wheel edges. It contains at most two disjoint rim edges, or at most one spoke with no rim edge. The wheel supports a packing of size two avoiding it.

The option argument in Lemma 6 applies now with $N'$ instead of the whole $N$. Indeed each option on $M$ must have a mark in $D$. No member of $M$ can have both ends in $D$, since a minimum cover of $D$ could then meet all its options. A member with one end in $D$ has that end on the rim and must have both its rim neighbors as tips, by the same minimum cover test. Both tips lie outside $A$. Thus $|N'|\le1$.

If $N'$ is empty, we can avoid the sole wheel mark of any option when packing the wheel, a contradiction. Otherwise choose a member $ab$ of $M$ touching its single edge by maximality. The common endpoint $a$ must be the rim endpoint of $ab$. Its two rim neighbors are outside $A$. Hence the edge of $N'$ must be the spoke at $a$, which already precludes both faces through either possible wheel mark of an option at $ab$. Thus the packing avoiding $N'$ avoids the mark as well, a final contradiction.

This proves Theorem 1. $\square$

The theorem does not require $J$ to have maximum degree three or to satisfy König's equality itself. It does require the matching deletion to leave a bipartite graph. Only the chosen component must be triangle-free. Other components of the same link may contain triangles.
