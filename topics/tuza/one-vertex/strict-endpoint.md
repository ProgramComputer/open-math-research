# Strictness of the endpoint test in a smallest exceptional graph

Proposed partial theorem, 26 December 2026. Use the hypotheses of [the weak endpoint bound](weak-endpoint.md). As there, $W$ is a smallest exceptional graph, $h=\nu(W)$ and $L_v=W[N_W(v)]$ is the full link at $v$.

**Theorem 1.** For every vertex $v$ of $W$ and every nonempty matching $M$ in $L_v$, the edges of $L_v-M$ touching $V(M)$ require strictly more than $|M|$ vertices to cover them.

This gives the full conclusion of [Shi's endpoint lemma for first failures](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L271) in the different setting of a smallest exception at deficit one. There is no restriction on triangles in $L_v-M$. The [comparison with the twelve supports of AI Math Experiments](core-comparison.md) identifies the second minimum in a first failure and explains which restrictions on it were already reported. We do not conclude that every near-tight graph satisfies the endpoint restriction, or that a smallest exceptional graph is impossible.

Suppose the conclusion fails. By the weak endpoint bound there is equality. Write $X=V(M)$, $m=|M|$, and take a cover $C$ of the indicated edges of size $m$. Put

$$
B=W-M-\lbrace vx:x\in X\rbrace.
$$

The [classified remainder exclusion](no-classified-endpoint.md), [support theorem](full-support.md) and [unavoidable edge exclusion](unavoidable-endpoint.md) give three facts.

1. The graph $B$ is near-tight with $\nu(B)=h-m$.
2. All vertices except possibly $v$ lie on its triangle support.
3. Every edge of $B$ is avoidable in a maximum packing.

By minimality of $W$ and [Lemma 5 of the core reduction](bipartite-core.md), the unclassified component $P$ of $B$ is a five-wheel, a five-clique missing one edge, or a central clique $D$ with attached units $U_l$ along edges $l$ of $D$. In the last case $D$ is a four-clique with a nonempty pairwise intersecting set of attachment edges, or a five-clique with one attachment. Each $U_l$ is a four-clique or five-clique, intersects $D$ precisely in $l$, and shares only the common attachment endpoint with each other attached unit. There are no further triangles in $P$. Every shape has diameter two. Hence $B$ induces exactly $P$ on its vertices, and every other triangle component of $B$ is an isolated unit meeting $P$ in at most one vertex.

We first obtain alternative triangles for matching edges with an endpoint outside $P$. This will exclude all isolated units. We then use the diameter bound to locate both endpoints of every matching edge and determine all its alternative triangles.

## 1. Options outside the component

For $xx'\in M$, an option is a triangle $xx'p$ with $p\ne v$, and its marks are $xp,x'p$. The matching member is covered if $x$ or $x'$ belongs to $C$. For any minimum cover of $B$ some option at each covered member misses this cover, since paying for $M$ and the spokes to $C$ costs exactly $2m$ and no matching payment can be saved.

Call an option clean if its marks are outside all isolated units. We may require cleanliness as well as avoiding any given minimum cover of $P$. Indeed each isolated unit can pay all marks of options at **one fixed member** in a minimum cover, since a missing endpoint sees at most one vertex of the unit in $B$. This is the same argument as in [the proof for an unavoidable edge](unavoidable-endpoint.md).

If $x$ is outside $P$, only $x'p$ can be a mark in $P$. The possible tips in $P$ are independent there, since otherwise $x$ would belong to the component.

**Lemma 2.** For each covered $xx'$ with $x$ outside $P$, choose a clean option so that the following hold.

* In a five-wheel, any mark in $P$ is a rim edge.
* In a five-clique missing one edge, there is no mark in $P$.
* For a central clique with attachments, no mark lies opposite the attachment edge in an attached four-clique.

For any two **distinct** possible marks in $P$ after these restrictions, a maximum packing of $P$ can avoid both, with the only possible exceptions forming a matching on the set of marks. In other words, each mark has at most one distinct incompatible mark.

**Proof.** In a five-wheel, if $x'$ is the center then at most two spokes can occur as marks since the tips are independent on the rim. If $x'$ lies on the rim there is at most one possible spoke. Any two spokes can be paid in a minimum cover. The remaining three rim vertices induce at most a two-edge path, covered by one more spoke. An optimum packing can avoid two prescribed rim edges, as at least three of the five faces remain and two are nonconsecutive.

In a five-clique missing the edge $ij$, independent tips give at most one mark unless their set is $\lbrace i,j\rbrace$. Any one mark can be paid and so can both $x'i,x'j$, by taking those two edges and the edge between the two remaining vertices of the central triangle. For a single mark in the central triangle, pay that whole triangle instead.

In the attached case, a minimum cover can pay a shared edge $l$ in both $D$ and $U_l$, and use any minimum covers in the remaining attached units. This saves one on the separate cover costs. Indeed the packing number of $P$ is the sum of the clique ranks, achieved by avoiding the corresponding attachment edge in every attached unit, and $P$ is near-tight. In an attached four-clique the edge opposite its attachment can therefore be paid. At most one such edge touches $x'$, since its ends are private in that attachment. This proves the restrictions.

For two marks both in $D$, pack $D$ avoiding them, unless they are opposite in a four-clique. Each attachment can avoid its shared edge. For two marks in the same attached unit, pack it avoiding the two marks, with the same exception, and pack $D$ avoiding the shared edge. In every other case, pack $D$ avoiding its mark if present and each attachment avoiding its shared edge and its own mark if present. This is possible by the restriction on opposite edges. Here the elementary facts are that a four-clique can avoid two incident edges and a five-clique can avoid any two edges. The only remaining conflicts are opposite pairs in four-cliques. An edge shared by $D$ and a four-clique attachment cannot be opposite a surviving mark in that attachment, so the claimed bound on incompatibility follows. $\square$

## 2. An isolated unit with one vertex outside the link

No isolated unit contains $v$, since all of its exposures would touch $v$. Use again the matching condition on unexposed edges from the [triangle deficit](triangle-deficit.md) and [five-clique exposure](five-exposure.md) theorems. For an isolated unit $U$ put $A=V(U)\cap N_W(v)$. By [Section 1 of the classified remainder proof](no-classified-endpoint.md), at most one vertex of $A$ is unmatched and at most one lies outside $C$. Also $|A|\ge3$ for a four-clique and $|A|\ge4$ for a five-clique.

Suppose $U-A=\lbrace d\rbrace$. At least $|A|-1\ge2$ vertices $x\in A$ are active, meaning $xd$ is exposed. Each is matched to a vertex $x'$ with $x'd$ on the triangle support of $B$, since $d$ lies outside the link and $x'd$ can lose at most one triangle.

Fix an active $x$ and $z\in A\cap C$ distinct from $x$. When $z$ is matched to $z'$, take a clean option $zz'p$. We can replace the matching triangles on $xx'$ and $zz'$ by

$$
xx'd,\qquad zz'p,\qquad vxz
$$

provided the old packing of $B$ can avoid the edges used. Here $p$ is outside $U$ and $p\ne x'$ since $x'$ already sees $d$ in $U$ in $B$. The displayed triangles are edge-disjoint. When $z$ is unmatched leave out its matching triangle and option, requiring avoidance of $vz$ instead. We can always avoid $xd,xz$ in $U$.

Suppose $z$ is outside $P$ and $x'd$ belongs to a different isolated unit $V$. Then $V$ has just the one edge $x'd$ to avoid. The option has at most one mark in $P$, and when $z$ is unmatched only $vz$ could require avoidance instead. Thus the replacement augments the packing. If $d$ were outside $P$, we could always do this. Choose $z$ outside $P$ first, using $|A\cap C|\ge2$ and the fact that $U$ meets $P$ in at most one vertex. Then take any different active $x$. Every $x'd$ is on the triangle support, hence in an isolated unit in this case. If $d$ belongs to $P$ instead, then all choices of $z$ are already outside $P$, so we may first fix any active $x$.

It follows that $d\in V(P)$ and **every** active $x$ has $x'd\in E(P)$. All $z\in A\cap C$ are then matched, or the replacement works since $vz$ is off the entire support. Take an active $z\in A\cap C$, possible since at most one vertex of $A$ lies outside $C$. Choose a different active $x$. Both $x'd,z'd$ belong to $P$.

Only the mark $z'p$ of our clean option can possibly be in $P$. If it is, then $p$ is not adjacent to $d$ in $P$, as otherwise $zdp$ would expose $zd$ in $B$. For a five-clique missing one edge or for a wheel with $z'$ the center, Lemma 2 lets us choose an option avoiding $P$ altogether. If $z'$ is a rim vertex, its three neighbors are the center and two rim neighbors. Among these, at most one is distinct from $d$ and nonadjacent to $d$, giving at most one candidate mark. A minimum cover can pay any one rim edge by adding two spokes covering the remaining four-edge path. A single spoke is also payable. So here too we may avoid $P$.

In the attached shape, $x'd$ and $z'p$ cannot occur in the same constituent clique since $d,p$ are nonadjacent. If $z'p$ is in an attachment, $z'$ lies on its shared edge, as $z'$ sees $d$ outside it. Thus this mark may be avoided together with the shared edge. Avoid $x'd$ too if it is in $D$ or can be avoided with its own shared edge in an attachment. Otherwise $x'd$ is opposite the shared edge $l$ in an attached four-clique. Avoid $l$ in $D$ instead. In this last case $z'$ belongs to $l$, since $d$ is private, $z'$ sees $d$ and $z'$ also sees $p$ outside this unit. Thus even if $z'p$ lies in $D$, the two edges to avoid in $D$ meet. This proves simultaneous avoidance and gives the forbidden augmentation.

## 3. An isolated unit contained in the link

If $U=A$ has order four, apply [Section 3 of the classified remainder proof](no-classified-endpoint.md). The four matching mates provide the directed four-cycle there. The four options on this cycle and the two triangles through $v$ on its diagonals replace four matching triangles and one in $U$. The old marks outside $U$ have distinct ends in $U$. Any other isolated unit, and also $P$, can contain at most one such mark since each meets $U$ in at most one vertex. Each can avoid it. This is an augmentation.

Let $U=A$ have order five. If $z\in U$ is unmatched and outside $P$, take a matched $x\in U\cap C$ outside $P$. Its clean option meets $P$ in at most one edge. Use this option and $vxz$ in place of its matching triangle, avoiding $xz$ in $U$. The spoke $vz$ is outside the triangle support, so this augments.

There are now at least three matched vertices of $U\cap C$ outside $P$. Fix three of them and take options as in Lemma 2. If the options are pairwise edge-disjoint, the marks in $P$ are distinct. By Lemma 2 two of the options can be used while retaining an optimum packing in $P$. For these two vertices $x,y$ replace the two matching triangles by their options and $vxy$, avoiding $xy$ in $U$.

If two options at $x,y$ conflict, their tips must be the mates $y',x'$ respectively, since the tips are outside $U$. Thus $x'y$ belongs to the clean option at $y$ and is off the entire triangle support, as $y$ is outside $P$. For the third vertex $z$ take its chosen option. Use it with $xx'y$ and $vxz$ in place of the matching triangles at $x,z$. The option at $z$ cannot use $x'y$ since neither endpoint is on its matching edge. Avoid $xy,xz$ in $U$ and at most one edge in $P$. This augments again, completing the exclusion of isolated units.

## 4. Both endpoints now lie in the component

By the support theorem all vertices except possibly $v$ lie in $P$. In particular both endpoints of every matching edge are nonadjacent vertices of $P$. Their option tips all lie in $P$ and are common neighbors there, since $B$ induces $P$ on its vertices.

Every vertex $u\ne v$ of degree three in $P$ must gain two neighbors to attain degree five in $W$. The only available edges are its matching edge and the restored spoke $vu$. In particular $u\in X$, and if $v$ lies in $P$ then $u$ cannot already be adjacent to $v$ there.

For a five-wheel, in fact no matching is possible. Every vertex in the wheel is adjacent to a rim vertex of degree three. Thus $v$ is outside $P$ and every rim vertex is matched. The center has no nonneighbor in $P$, so five rim vertices would have to be perfectly matched.

In a five-clique missing one edge the entire nonempty matching consists of that single missing edge. If $v$ belonged to $P$, it would have at most one nonneighbor there, whereas both matched vertices must be nonneighbors of $v$. Thus $v$ is outside $P$. All five vertices see $v$ by the degree bound at $v$. The edges from the two tips to the other three vertices require at least two cover vertices, contrary to $m=1$.

Consider the attached shape. Each attached unit has at least two private vertices of degree at most four in $P$. We show that at least one matching member is covered.

Suppose $C$ misses $X$ entirely. Then $X$ is independent in $P$, since any edge there is in the link outside $M$ and touches $X$. If an attached four-clique exists, its two private vertices have degree three and are adjacent. Neither can be $v$, since the other would still be adjacent to $v$ in $P$. Thus both belong to $X$, a contradiction. The same applies to a central four-clique with one attachment. The remaining possibility has only five-clique attachments. If $v\in P$, every private vertex other than $v$ must belong to $X$, since a vertex outside $X\cup\lbrace v\rbrace$ then gains no new edge. Each attachment has three private vertices, again impossible. Thus $v$ is outside $P$. Any member of $X$ private to a five-clique attachment forces its other two private vertices into $C$. No two members of $X$ lie in the same attachment. At most one member of $X$ is central, so $|C|\ge2(2m-1)>m$, a contradiction.

Take a covered member $xx'$. If the ends are private to different attachments, the only possible tip is the common vertex of the two attachment edges. One can pay the mark in the first unit and obtain the cover saving on the second attachment, impossible by Section 1.

Otherwise one endpoint $x$ is private to an attachment along $l=ab$ and $x'$ belongs to $D$ outside $l$. The only possible tips are $a,b$. If either clique is a five-clique it can pay both of its marks together with $ab$, by putting the three vertices in the triple of a triple-pair partition. Pay $ab$ also in the other clique, again saving one. If both are four-cliques and there is another attachment, say along $ac$, save one on $ac$. In $D$ the two opposite edges of the cover are $ac$ and the edge joining the other two vertices. Thus this cover pays one of $ax',bx'$, according as $x'=c$ or not. In the unit attached along $ab$ pay the mark from $x$ to the other tip. Again all options are hit.

Only two four-cliques sharing one edge remain. Every vertex of $P$ is adjacent to at least one of the four private vertices, all of degree three. Hence $v$ lies outside $P$ and all four private vertices are matched. Neither shared vertex can be matched, so $m=2$. The vertex $v$ has at least five neighbors and therefore sees at least one shared vertex. The edges of the two private pairs, together with the four edges to that shared vertex, require at least three cover vertices. This last contradiction proves Theorem 1. $\square$
