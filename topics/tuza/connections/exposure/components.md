# Triangle components after removal of a triangle

[Reviewed](review.md) partial theorem for [Tuza's conjecture](https://doi.org/10.1007/BF01787705). An [additional review](extension-review.md) covers the strengthening to all labels. No Lean or Rocq claim.

Let $G$ be a finite simple graph violating $\tau(G)\le 2\nu(G)$ although each proper edge restriction satisfies the inequality. Here $\nu$ counts the largest packing of edge-disjoint triangles and $\tau$ the smallest edge set meeting every triangle. Rank means packing number throughout.

**Theorem.** For every triangle $T$ of $G$, the graph $H=G-E(T)$ has at most three labels in total, counting every nonempty triangle component once and every remaining edge on no triangle separately. The vertices of the component graph are the actual triangles of $H$, joined when they share an edge. Thus an edge lying on no triangle of $H$ does not count as a nonempty component.

The distinction between the triangles of $G$ and $H$ matters. A page of $T$ is another triangle on one of its edges, called the base. The two other edges are the spokes and their common vertex is the tip. We call pages on the same base a book. Even when two spokes belong to distinct triangle components of $H$, they still form a page in $G$. Such split pages prevent direct application of a triangle gluing theorem.

## 1. Active pages

Put $k=\nu(G)$. Deleting any edge and paying it back shows $\tau(G)=2k+1$. For each nonempty edge set $W$,

$$
2k+1\le |W|+\tau(G-W)\le |W|+2\nu(G-W).
$$

A packing of $H$ can be enlarged by $T$, so $\nu(H)=k-1$ and $\tau(H)=2(k-1)$. Call a graph tight if $\tau=2\nu$. For a tight proper restriction of $G$, deleting $s$ edges costs at most $\lfloor s/2\rfloor$ packed triangles, by buying the edges back. In particular one edge can be avoided in a maximum packing.

Label each edge of $H$ by its triangle component. Give each edge not on any triangle of $H$ its own separate label. Write $H_i$ for the graph consisting of all edges of label $i$ and $h_i=\nu(H_i)$. These pieces are tight since both parameters add, and each obeys Tuza. A label is positive when $h_i>0$. The support of a page is the set of labels on its two spokes. A split page has two labels. An internal page has just one.

A page is active if some maximum packing of $H$ avoids both its spokes. Each book has an active page. Indeed, the displayed bound gives a maximum packing of $G$ avoiding the two other bases. It must use the remaining base or $T$ could be appended. Removing the page on that base gives the assertion. Every split page is active by single-edge avoidance in the two pieces.

Active pages of distinct books have intersecting supports. If the tips agree, the pages share a spoke. If the tips differ and the supports are disjoint, combine the two local avoidance witnesses with maxima of the remaining pieces, then append both pages to exceed $k$.

A choice of three active pages, one per book, cannot have distinct tips and supports $01,02,03$ on four distinct labels. Here $ij$ denotes the unordered pair of labels $i,j$. The marks are the spokes of the chosen pages. Indeed the three marks in $H_0$ cost at most one packed triangle and each other piece has at most one mark. Appending all three pages then exceeds $k$. When active pages in different books on $01,02$ have a common tip, the third page at that tip has support $12$ and is also active. This last observation uses the closure of the triangle family in an actual graph.

## 2. Removing a piece while keeping split pages

Say label $i$ is forced by a book if it lies in the support of every active page of that book. Suppose no book forces $i$.

**Lemma 1.** For any two bases $b,c$, some minimum cover of $H_i$ covers all internal pages of these two books in $H_i$.

Indeed, let $d$ be the third base. An active page of book $d$ avoiding label $i$ gives a packing of size $k-h_i$ in $G-E(H_i)$ using that one base only. Use the active page and a maximum packing of each other piece avoiding its spokes. A gain over $h_i$ in $H_i+\lbrace b,c\rbrace$ would combine with it to exceed $k$. Here addition puts back the indicated edges. Thus $H_i+\lbrace b,c\rbrace$ has rank $h_i$ and its minimum cover has size $2h_i$. Since $H_i$ alone requires $2h_i$, this cover uses only edges in $H_i$. The terminals of $T$ are independent in $H$, so adding two of the three edges introduces only internal pages in this piece.

**Lemma 2.** Every non-forced positive label occurs on split pages of at least two books. If no two books have a split page with the same support, then two of these pages can be chosen with distinct tips.

For this proof let $D$ consist of the edges of $H_i$ that are spokes of split pages. Retain $D$ and delete $E(H_i)\setminus D$ from $G$, obtaining $J$. The edges of $D$ run between vertices of $T$ and outside vertices. Hence $D$ is triangle-free, and $J$ is proper since $h_i>0$.

Any cover of $J$ uses some base of $T$. By Lemma 1 we can add $2h_i$ edges to cover $G$, taking care of the other two internal books in $H_i$ as well as $H_i$ itself. All split pages survived. Thus

$$
2(k-h_i)+1\le\tau(J)\le 2\nu(J).
$$

A maximum packing of $J$ must use at least two edges of $D$. Otherwise it extends by a maximum packing of $H_i$ avoiding its at most one mark, which would exceed $k$. Any triangle in $J$ touching $D$ is a page. A non-page would be a triangle of $H$ in $D$.

If two split pages use these marks, they come from distinct books and have distinct tips. The other possibility is a retained internal page with both spokes in $D$. In that case the third spoke at the same tip exists, and lies in a different piece. Hence the two other books have split pages at that tip, with identical supports. This proves both assertions.

A label of rank zero also occurs on split pages of two books. Its unique edge lies on at least two triangles in $G$. Otherwise deleting the two other edges of its only triangle would preserve the packing number and permit that triangle to be appended, or the edge was irrelevant. Both triangles must be pages on different bases and share that spoke.

Thus every label occurs on an active page. Indeed this is automatic for a forced label, and otherwise follows from Lemma 2 or the rank-zero observation.

## 3. The case of pairwise intersecting supports

In the remaining argument supports refer to active pages. We refer to the books or their bases by $A,B,C$. In particular, $H_i+B$ adds the base of $B$ to $H_i$. A maximum packing of this graph has more than $h_i$ triangles exactly when an internal page of book $B$ in $H_i$ is active. In one direction remove the triangle using the new base from the larger packing and take maxima elsewhere. In the other append the active page to a packing of $H_i$ avoiding its spokes.

Suppose all supports of active pages are pairwise intersecting, including supports within a book. A family of singletons and pairs with that property either uses at most three labels or all its members contain a common label $0$. To see this, if there is a singleton the assertion follows. Otherwise take two distinct pairs $01,02$. A member missing $0$ must be $12$, after which all pairs lie in this triple.

Suppose a common label $0$ exists with at least three other labels, called leaves. A choice of split pages from the three books on three distinct leaves is impossible. Their tips must be distinct, since otherwise the common tip gives a split page supported on two leaves and missing $0$. The three-page observation in Section 1 now applies.

If all three books have split pages, each book occurs at some leaf. Two books cannot both be restricted to one and the same leaf. Indeed each other leaf would then occur in only the remaining book. There are at least two such leaves so neither is forced by that book, contradicting Lemma 2 or the rank-zero observation. Every leaf occurs in some book. Thus Hall's matching inequalities give a choice of three distinct leaves, which is impossible.

Consequently some book $C$ has no split page. Choose different leaves for the other two books $A,B$. This is possible since neither can also lack split pages. Otherwise the remaining book alone has all the leaves, none forced, contrary to Lemma 2 or the rank-zero observation. Likewise if $A,B$ have split pages but cannot be assigned different leaves, only one leaf could occur.

All active pages of $C$ are internal in $H_0$. For each leaf $i$, the graph $H_i+C$ has rank $h_i$ since there is no active internal page there. It has a minimum cover of size $2h_i$ using only the edges of $H_i$. Now $H_0+C$ must have cover number $2h_0+1$, since a cover of size $2h_0$ together with the leaf covers and the two bases $A,B$ would cover $G$ too cheaply. Choose pages of $A,B$ on two different leaves. They have distinct tips. Delete their two marks in $H_0$ from $H_0+C$. A packing of size at least $h_0$ remains, by the cover bound after paying the two marks back. Use maximum packings avoiding the individual leaf marks elsewhere and append the two pages. This exceeds $k$, completing the star case.

## 4. Disjoint supports

Suppose there are disjoint supports. They are in one book $A$. Their union has at most four labels. Both other books must have supports of size two, with one label from each of the disjoint supports. No other label can occur. Such a label cannot be forced by any book, and it could only occur on pages of $A$, contrary to Lemma 2 or the rank-zero observation.

Suppose there are four labels in total. The following reduction includes labels of rank zero. We may write $12,34$ for the disjoint supports in $A$. Every label occurs in one of the other two books. Indeed if a label is absent from both, it is not forced and Lemma 2 or the rank-zero observation applies. Among pairs of the bipartite graph on $\lbrace 1,2\rbrace ,\lbrace 3,4\rbrace$ covering all four labels, two are disjoint. They have to be in the same book, say $13,24$ in $B$. Intersecting both of them leaves just $12,34$ for $A$. The third book $C$ has $14$ or $23$ or both. By symmetry take $14$.

The following argument for four labels is due to the [initial independent reviewer](review.md#proposed-strengthening-from-this-review), and passed a [separate review](extension-review.md).

For a support $ij$ in book $F$, call endpoint $i$ usable if the two other pairs incident with $i$ occur at distinct tips, one page on each pair. Denote these tips by $t,u$. The two other pairs are in the two books different from $F$. By the forbidden three-page star, every page of support $ij$ must be at $t$ or $u$. At a shared tip its spoke in $H_i$ must be the same as that of the page already selected there. Indeed their common spoke has to belong to both supports.

We can pay for all those pages within a minimum cover of $H_i+F$. Every $H_q+F$ has rank $h_q$ since there are no active internal pages. If $H_i+F$ had a packing of size $h_i$ avoiding both selected marks there, we could append the two selected pages. Each other affected label has only one mark to avoid. This would give $k+1$ triangles in $G$. Hence the rank drops on deleting the two marks. At rank zero this is already impossible. Otherwise paying them back into a residual cover gives a cover of size at most $2h_i$. That is also the required minimum on $H_i$ alone. This cover absorbs all internal $F$ pages there as well.

If $23$ is absent then pages on $12,13$ necessarily have distinct tips, or their third page would give $23$. Thus 1 is usable for $14$, the only split support in $C$. If all six pairs occur, at most one pair at a given $i$ can fail the usability test there. Two failures would force all three incident pairs to have the very same singleton set of tips. This requires four labels on at most three spokes. Pairs failing at both ends therefore form a matching. Each of the three books is a perfect matching of these four labels. Since the failing matching has at most two edges, some book $F$ has a usable end on each pair. The ends for its two pairs belong to different labels.

In both cases choose the indicated book, apply the minimum-cover construction independently at the usable ends, and take minimum covers of $H_q+F$ elsewhere. The resulting $2(k-1)$ edges cover $H$ and all pages of that book. Buy the other two bases to contradict strict failure. This rules out four labels. $\square$

## 5. Scope and possible continuation

The bound of three includes the rank-zero labels. The argument uses no classification of tight graphs.

One next question is whether the three positive labels can all occur. When all active supports are pairs on three labels and all three pairs occur, try to choose three distinct tips, one per book and one per support. If this succeeds, every pair of these prescribed pages can occur in a maximum packing avoiding the third base, since their four marks cost at most one packed triangle. The whole triple has a different behavior, as in [Peng's parity analysis, §3](https://gist.github.com/Magicalliuning/d0b70fbe66e9acaa0ff98b17666ddc9a/50ac5b1145a3cb828a2760c1cee4d6232ad728d3). Each shared component blocks its pair of marks or the corresponding two pages would augment. Thus all six marks cost three triangles, and the three prescribed pages cannot occur together in a maximum packing. One should also check the remaining two-leaf star before concluding anything for all three-component deletions.

See the [source comparison](sources.md) for the related parity and interface arguments.
