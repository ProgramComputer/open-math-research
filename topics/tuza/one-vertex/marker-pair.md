# Two unclassified components in the triangle reduction

Continuation of [the triangle reduction](markers.md), 26 December 2026. No formal verification or priority claim. The same convention on books, tips, marks, triangle components and first failures applies. In this note $\nu(D)=h$ and $D$ has two unclassified triangle components. By Theorem 3 of the triangle reduction their deficits $2\nu-\tau$ must be one and two. Write $C$ for the near-tight component and $B$ for the component with deficit two. In particular $\tau(D)=2h-3$. The terminals are independent in $D$.

## 1. What every pair of books has to do

A page meeting $C$ in exactly one mark is split at $C$. For any two books, call a minimum cover of $C$ admissible if it hits every page of the two books with both marks in $C$, and also every split page with an unavoidable mark in $C$. All these pages are assignable to $C$ in the sense of the triangle reduction. A component is a **clique minus a base** if it is a four-clique or five-clique with just one base removed.

**Lemma 1.** Fix two books and any admissible cover $K$ for them. Then the two books supply pages at distinct tips, one from each book, split between $C$ and $B$, with the following properties.

* Both marks in $C$ miss $K$ and are individually avoidable but jointly meet every maximum packing of $C$.
* Both marks in $B$ are individually unavoidable. Deleting the two together decreases $\nu(B)$ by just one.

**Proof.** Let $J$ consist of the edges of $D$ outside $C$, the two bases, and the marks in $C$ of all split pages of the two books missed by $K$. The reinserted marks form a bipartite graph between terminals and tips. They are therefore on no triangle of $D$ retained in $J$, since an old triangle using an edge of $C$ uses only its edges. No page with both marks in $C$ survives because each meets $K$. By adjoining $K$ we can extend any cover of $J$ to the graph $F-e$ with just the third base absent. Thus for $r=h-\nu(C)$,

$$
\tau(J)\ge 2h-1-\tau(C)=2r.
$$

The graph $J$ is unclassified. Otherwise a reinserted mark in a clique component would lie on at least two pages, requiring both bases in the clique and hence the missing third base. No such mark could occur in the clique containing $B$. This clique therefore consists of old edges outside $C$ and at most one restored base. After deleting a single edge from either kind of clique all its remaining edges lie in one triangle component with deficit at most one. This contradicts $B$ having deficit two. Indeed the surviving edges all belong to $D$, and the clique already contained every edge of $B$.

Thus $\nu(J)\ge r+1$. Any packing this large must use two reinserted marks. Otherwise a maximum packing of $C$ avoiding the at most one mark used extends the packing past $h$ triangles in $F-e$. Here individual avoidance follows from admissibility. Consequently the packing uses two split pages, one per book at distinct tips. Their marks in $C$ must jointly block all maximum packings there by the same argument. Their marks outside $C$ must be individually unavoidable in $D$ outside $C$, since each single page is blocked in $D$ but its mark in $C$ is avoidable. Thus these other marks are in $B$. Removing both pages leaves at least $r-1$ members in the old pieces outside $C$, certifying the last assertion. $\square$

## 2. The near-tight component has no unavoidable edge

**Proposition 2.** The component $C$ is not a clique minus a base and has no unavoidable edge.

**Proof.** Suppose $C$ is a clique minus a base $uv$. Use the two books at the third terminal $t$. No assigned page of these books can have both marks in $C$, and none can meet an unavoidable mark there by the avoidance observation of Theorem 3 of the triangle reduction. Thus any minimum cover is admissible. The two pages of Lemma 1 would have marks $ua,vb$ for two distinct nonterminals $a,b$ in $C$ and $ta,tb$ in $B$. But $ab$ lies in $C$, so $tab$ joins the components. This excludes the case.

Suppose $g$ is unavoidable in $C$. By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $C-g$ is classified and some triangle $U$ through $g$ uses two other edges lying on no triangle in $C-g$. Every maximum packing of $C-g$ extends by $U$.

Every pair supplied by Lemma 1 must have a mark on $U$. Otherwise take a maximum packing of $C-g$ avoiding both marks and append $U$. This avoidance is possible because each clique sees at most one terminal, and so at most two incident marks. If $U$ has no terminal, $C$ is not a single triangle at a terminal. Thus Lemma 2 of the triangle reduction supplies an admissible cover for every pair of books. But no marks can be on $U$, impossible.

We may write $U=tab$ with the sole terminal $t$. Denote the other terminals by $u,v$. Both pairs $\lbrace tu,uv\rbrace$ and $\lbrace tv,uv\rbrace$ admit covers by Lemma 2 of the triangle reduction. Indeed the only remaining exception there is a single triangle at the common terminal of the two books. That would make $U$ a triangle at $u$ or $v$, which it is not.

Apply Lemma 1 to these two pairs. In each case the book at $t$ must use a mark $ta$ or $tb$ on $U$, and this mark is individually avoidable. Thus at least one of $ua,ub$ is in $B$, and at least one of $va,vb$ is in $B$. Since $ab$ is in $C$, none of these four edges can be in $C$. For example $ua\in B$ and $ub\in C$ would join the components via $uab$.

Fix the first pair. Its mark at $t$ belongs to $U-g$ and lies on no triangle of $C-g$. The other mark is $s c$ with $s\in\lbrace u,v\rbrace$ and $c\notin\lbrace a,b\rbrace$. The triangle $U$ cannot be the only triangle on $g$ in $C$. Otherwise $C$ would be a single triangle and the first mark would be unavoidable.

Take any other triangle $V$ through $g$. It misses the first mark since it shares only $g$ with $U$. No edge of $V$ is the second mark either. Indeed $V$ contains both ends of $g$, neither of which can be $s$ or $c$. Here $c$ is not $t$ since it is a tip. Each edge of $V$ other than $g$ touches $t,a$ or $b$, none of which is adjacent in $C$ to $s$. Thus no clique of $C-g$ sees the second mark and an edge of $V$ together. Take a maximum packing of $C-g$ avoiding both marks and both old edges of $V$. This is possible independently in every clique, as the two old edges of $V$ are incident. Appending $V$ contradicts Lemma 1. $\square$

## 3. The second component must have unavoidable edges

Since $C$ is near-tight with no unavoidable edge and is not a clique minus a base, every pair of books admits a cover by Lemma 2 of the triangle reduction. So every pair supplies the pages of Lemma 1.

**Lemma 3.** In a proper subgraph of the first failure $G$, a near-tight triangle component containing more than one triangle has at most one unavoidable edge.

**Proof.** For one unavoidable edge $e$ use the classified graph left by deleting it and a triangle $U$ whose other two edges are free there, as in Proposition 2. Any second unavoidable edge $f$ must lie on $U$, since otherwise one could avoid it in the classified graph and append $U$. Thus $f$ is free in that graph. Every other option on $e$ could be appended to a maximum packing of the classified graph avoiding its two old edges, producing a maximum packing missing $f$. Hence $U$ is the sole triangle on $e$ and the component consists just of $U$. $\square$

**Proposition 4.** For each base $i$, the pages of that book internal to $B$ are met by some minimum cover of $B$.

**Proof.** Put $b=\nu(B)$. The graph $B+i$ formed by adding just this edge to $B$ still has packing number $b$. Any gain would combine with the other components to exceed $h$ in $F$ with a base missing. If the desired cover does not exist, then $\tau(B+i)=\tau(B)+1=2b-1$. In this case the new edge has at least one page internal to $B$, so $B+i$ is a single near-tight component.

Use Lemma 1 on the other two books. Their two distinct marks in $B$ remain unavoidable in $B+i$. Indeed a maximum packing there avoiding one of these marks could be extended by its page and a maximum packing of $C$ avoiding the other mark of the page, together with all remaining component packings. This gives $h+1$ triangles while still missing one base. Two unavoidable edges contradict Lemma 3, proving the assertion. $\square$

**Proposition 5.** For every unavoidable edge $g$ of $B$, the graph $B-g$ is near-tight.

**Proof.** Since deleting $g$ lowers the packing number by one and the cover number by at most one, we need only rule out classified $B-g$. Suppose it is classified. We first describe $B$.

A triangle on $g$ has its two remaining edges in $B-g$. Call these its old edges. Each clique component there contains at most one old edge over all these triangles. This is the option observation of Shi's one-edge lemma. Indeed a clique misses at least one end of $g$, and a second old edge at the other end would give the missing endpoint two neighbors in the clique. Thus we may append any triangle on $g$ to a maximum packing of $B-g$ avoiding its old edges.

There is a second unavoidable edge $f$ in $B$, by Lemma 1. Each choice of triangle on $g$ must force $f$ in the packing just described. This is possible only if $f$ belongs to the chosen triangle or if $f$ is opposite an old edge of the triangle in a four-clique component of $B-g$. Indeed in a five-clique any two edges can be avoided by extending them to a four-cycle and taking the two triangles in the complement. A four-clique can avoid two incident edges. Since a fixed $f$ belongs to at most one such clique and the clique sees at most one old edge, at most one triangle on $g$ can force $f$ in this way. If $f$ itself is an old edge, its clique, if any, sees no other old edge. Thus $g$ lies on a unique triangle $U$.

Consequently $B$ consists of $U$ and at most two attached clique components of $B-g$, each sharing one old edge with $U$. All unavoidable edges of $B$ lie either on $U$ or opposite an attachment edge in an attached four-clique.

Each of the three books must have a page split between $B,C$ whose mark in $B$ is unavoidable, by Lemma 1. Such a mark is an edge $ta$ at a terminal $t$, with $a$ adjacent to another terminal $u$ by an edge in $C$. In particular neither the edge $ua$ nor a common neighbor of $u,a$ along two edges of $B$ is possible in $B$, since such a common neighbor would join the two components by a triangle.

If $U$ contains no terminal, the only available marks are opposite edges of its attached four-cliques. Each such clique contains at most one terminal. If all available marks use just one terminal, the book opposite that terminal has no such mark. Otherwise two cliques supply marks at distinct terminals $t,u$. A tip of either mark has a common neighbor in $B$ with the other terminal, since the two attachment edges of $U$ share a vertex. Hence neither mark can supply the book $tu$.

Finally suppose $U$ has a terminal $t$. To supply the book opposite $t$ one needs a four-clique attached along the edge of $U$ opposite $t$, with a terminal $u\ne t$ on its opposite edge. No other attachment can supply an unavoidable mark outside $U$, since its clique already contains $t$ on the attachment edge. Now the book $tu$ has no possible mark. The two nonterminals of $U$ already see $u$ in $B$, and the tip of the opposite edge in the attachment has a common neighbor with $t$ in $B$. This final contradiction proves the proposition. $\square$


## 4. A compulsory pair with distant ends

For edges $e,f$ of $B$ call the pair compatible when both are unavoidable and

$$
\nu(B-e-f)=\nu(B)-1.
$$

This section reduces the two-component case to a question about such pairs in a *single* component with deficit two.

**Proposition 6.** The component $B$ has a compatible pair of disjoint edges $e,f$ such that some endpoint of $e$ is at distance at least three in $B$ from some endpoint of $f$. In particular the two closed neighborhoods of these endpoints in $B$ are disjoint.

**Proof.** Orient a book $tu$ from $t$ to $u$ if it has a page split between $B,C$ whose mark $ta$ in $B$ is unavoidable and whose other mark is $ua$ in $C$. There can be more than one such page. There is no path of length at most two in $B$ from $a$ to $u$, since $ua$ belongs to $C$ and a common neighbor in $B$ would join the components. Every book has at least one orientation by Lemma 1 and Proposition 2.

Suppose first that every book has just one orientation. In the tournament on the three terminals some vertex $u$ has one incoming and one outgoing edge. Use Lemma 1 on these two books. The two marks in $B$ are compatible. The first is $ta$ with $ua\in C$, and the second is at $u$ with a different tip. The required distance follows.

Now suppose $tu$ admits both orientations. Let $e=ta$ and $f=ub$ be corresponding unavoidable marks in $B$, so $ua,tb\in C$. We have $a\ne b$. The four endpoints induce precisely the two edges $e,f$ in $B$. Indeed $tu$ is absent and $ab$ would create a triangle on $ta,tb$. We claim that the two marks are compatible.

Otherwise removing them lowers $\nu(B)$ by two. Since $B$ has deficit two, $J=B-e-f$ must be classified. By Proposition 5, $B-f$ is near-tight, with $e$ unavoidable. Shi's one-edge lemma gives a triangle $P$ on $e$ with its other two edges free in $J$. In the same way take a triangle $Q$ on $f$ with its old edges free. The two triangles are edge-disjoint because the four endpoints induce a matching. In fact **any** triangle on $e$ is edge-disjoint from any triangle on $f$. Each triangle can contain neither endpoint of the other base. The two tips, if equal, give only a shared vertex.

Every unavoidable edge of $B$ must lie on $P$ or $Q$, since one can extend any maximum packing of $J$ by these triangles and any single edge in $J$ can be avoided. Moreover an unavoidable edge $g$ on $P$ belongs to every triangle $P'$ on $e$. Otherwise extend a maximum packing of $J$ avoiding both old edges of $P'$ by $P'$ and $Q$. The edge $g$ is free in $J$ if it is different from $e$, so this packing avoids $g$. Likewise each unavoidable edge of $Q$ is on every triangle through $f$.

It follows that deleting an unavoidable edge of $P$ and one of $Q$ loses two triangles. Any surviving packing then avoids every triangle through $e$ and $f$ and lies in $J$. But the third terminal $v$ belongs to neither $P$ nor $Q$ by terminal independence. Apply Lemma 1 to the books $tv,uv$. Their compatible marks must lie at $t,u$ respectively, one on $P$ and one on $Q$. This contradiction proves the claim and the required distance follows as before. $\square$

A general prohibition on compatible pairs with these distant ends would therefore exclude the two-component case entirely. This is a sufficient next step. It is not an asserted property of all graphs.
