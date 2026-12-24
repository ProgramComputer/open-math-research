# The sharp deficit for a forest of exceptional owners

Reviewed strengthening of the [forest theorem](forest.md), 24 December 2026. The argument uses the definitions, unit and tip lemmas, and rooted cover construction there. [Independent review](../forest-review-final.md). No formal verification or priority claim.

**Theorem.** Suppose that the exceptional owners of a maximum packing $P$ have an intersection graph that is a forest with $c$ connected components. Write $k=|P|$. Then

$$
\tau(G)\le 2k-\lceil c/2\rceil .
$$

The term $\lceil c/2\rceil$ is best possible for every $c$.

The rooted construction uses at most two payments per exceptional owner on average. Each tree can save one payment if we make a suitable choice in at most one unit cover. Different trees may call for incompatible choices in one unit. We prove that at least half the savings survive these conflicts, allowing an extra edge in some four-clique covers.

## A constraint at a marked pair

Suppose a marked pair $X=vab$, $Y=vde$ has disjoint cross edges $ad,be$. Put $S=\lbrace v,a,b,d,e\rbrace$. Suppose $abz$ is a page with $z$ outside $S$.

**Claim.** There exist four-clique units

$$
H=\lbrace a,d,f,g\rbrace,\qquad K=\lbrace b,e,f,g\rbrace
$$

sharing the edge $fg$, where $f,g$ lie outside $S$.

Call a common neighbor of $a,b$ in $R$ a tip. A unit through $a$ or $b$ contains at most two tips. Indeed, for two tips $f,g$ in a unit through $a$, the triangle $bfg$ lies in another unit, since no unit contains both $a$ and $b$. Thus $fg$ is shared and unused. Three tips in one unit would give an unused triangle. The same argument applies on the other side.

Suppose first that no unit containing $ad$ shares an edge with a unit containing $be$. If no unit containing $a$ shares an edge with any unit containing $b$, the repacking in the local lemma of [forest.md](forest.md) applies to $ad,az$ and $be,bz$. This would permit $vad,vbe,abz$ in place of $X,Y$, an impossibility.

Thus choose units $H$ through $a$ and $K$ through $b$ sharing an edge $fg$. Both endpoints are tips. Neither is $v,a,b$, and they cannot be $d,e$ together since $de$ is absent from $R$. Choose the names so that $f$ is outside $S$. We change the page from $abz$ to $abf$. We need to free $ad,af,be,bf$.

Have $H$ avoid $af$ and $K$ avoid $bf$. If $ad$ lies in $H$, have $H$ avoid it too. Otherwise, if $ad$ is packed, use its unit $A$ to avoid $ad$ and any shared edge with $H$. These edges are incident to $a$. In particular $A$ cannot use $af$, even if that edge belongs to both units. Apply the same rule for $be$, using $K$ and, when needed, another unit $B$ through $b$. At least one of $H,K$ does not contain the corresponding cross edge, by our supposition. Ask that unit also to avoid $fg$, which meets its first forbidden edge at $f$.

No other conflicts occur. If $A$ shared an edge with $K$, both endpoints would be tips in $K$, so the edge would be $fg$. Then $A$ and $H$ would both contain $a,f,g$, impossible for distinct units. Likewise $B$ does not share an edge with $H$. Units $A,B$ cannot share an edge by the supposition on $ad,be$. All units need avoid at most two incident edges. Repacking them as in the forest proof and adding $vad,vbe,abf$ gives the contradiction.

Consequently some unit $H$ containing $ad$ shares an edge $fg$ with a unit $K$ containing $be$. Now both $f,g$ lie outside $S$, since neither unit can contain both $a,b$ or both $d,e$, and neither contains $v$. If $H$ is a five-clique with fifth vertex $h$, it can avoid $ad,af,fg$ by packing $agh,dfh$. Unit $K$ can avoid $be,bf$. This again permits $vad,vbe,abf$. By symmetry neither unit can have five vertices, proving the claim.

In this configuration $ad$ and $be$ are packed. They are opposite the unused edge $fg$ in their respective four-cliques. Moreover $ae$ and $bd$ are absent. For example, if $ae$ is present, it lies in $R$ by the forest hypothesis. At least one of $af,ag$ is packed since $fg$ is unused. Taking $af$ by symmetry, the triangle $aef$ of $R$ must lie in a unit. Its packed edge $af$ belongs to $H$, which does not contain $e$, a contradiction. The same argument excludes $bd$.

## One possible saving in each tree

Each tree saves one payment either unconditionally or by requesting a packed edge in a unit cover. The requested edge always has at least one endpoint in an exceptional owner of the requesting tree.

* If a type 3 owner is present, root the tree there. Some spoke from the owner to its tip is packed, for otherwise this owner would belong to a unit. The spoke lies in $R$, so request it in its unit. Choose the root cover containing this spoke. The other payment covers the root and the remaining page.
* In the absence of type 3 owners, an unmatched type 2 owner at the root saves its extra payment without any request. If there is no such owner but there is a type 1 owner, root at it. Every child is type 1 or the parent of a marked pair, so it has paid both edges through the shared vertex. One edge at the root suffices. Again no request is needed.
* Otherwise all owners are type 2 and the marked pairs form a perfect matching. Root at an endpoint of one such pair $X,Y$. All other neighbors of $X,Y$ are parents of marked pairs and have paid all their own edges. We may change the four payments at $X,Y$ without affecting any other adjacent pair.

In the last case, if either owner has a page with tip outside $S$, apply the claim (interchanging $X,Y$ if needed). Request the packed edge $ad$ in $H$. The three additional edges $ab,de,vb$ meet both owners, all their pages and the remaining cross triangle $vbe$. In isolation even more is possible. Opposite pairs $ad,fg$ and $be,fg$ cover the two units. Together with $ab,de$ this uses five edges for the two units and the marked pair combined.

If all pages at the pair lie on $S$ and an edge of $S$ is absent, put its ends in a triple and put the other two vertices outside that triple in a pair. At most three internal edges meet every triangle on $S$, so we save without a request. If all pages lie on $S$ and it is complete, some cross edge is packed, for otherwise $X,Y$ lie in a five-clique unit. That edge is in $R$. Request it in its unit and put its endpoints in the triple, leaving at most three additional payments.

When a request is not honored we retain the original rooted cover for its tree. The edge sets of the unit covers still meet every triangle of $R$. In particular separate trees never depend on each other's choices.

## Coordinating the requests

Different trees have disjoint vertex sets in $G$. For each request choose a vertex in its tree that is an endpoint of the packed edge requested in the unit. Within one unit these chosen vertices are distinct. Thus a five-clique receives at most five requests. A four-clique receives at most three, because all packed edges there belong to its packed face.

In a four-clique with one or two requests, honor at least one using an opposite pair. With three requests, if two coincide, honor those two. If all are distinct, take the three edges of the packed face. They cover every triangle of the clique, and the three saved tree payments offset the one extra unit payment with a net saving of two.

A five-clique cover can contain any two prescribed edges. For incident edges put the three endpoints together, and for disjoint edges put them in separate parts of sizes three and two. Thus up to four requests pose no difficulty. With five requests containing a repetition, take the repeated edge and one other, honoring at least three. With five distinct requests, recall that the packed edges are two edge-disjoint triangles. At least one entire triangle is requested. Use its vertices for the triple, honoring at least three requests.

A repeated request for the same packed edge from different trees saves a payment in each tree, because the edge was already bought in the unit. Summing all net savings gives at least $c/2$. The deficit is an integer, proving the bound.

## Sharpness

Take the union of the three four-cliques on $xyzu$, $xyab$, and $yzcd$, with all eight letters distinct and no other edges. Every triangle is contained in at least one of the three cliques, so the packing $xyz,xab,ycd$ is maximum. In this packing the central clique is a unit. Each other clique shares a packed edge with it, and neither outer owner belongs to a unit. Thus the intersection forest consists of two isolated vertices.

Each four-clique requires two cover edges. A cover of size four would have to count both $xy,yz$ twice among the three clique covers and use exactly two edges in each clique. The incident edges $xy,yz$ fail to meet $xzu$ in the central clique. Hence at least five edges are necessary, and the theorem gives five. Disjoint unions of this graph, with one extra isolated triangle for odd $c$, attain equality for every positive $c$. A single four-clique attains equality for $c=0$.
