# Two exceptional owners

24 December 2026. [Independent agent-assisted review](two-review.md) passed. We use the [unit](units.md) and [tip](path.md) lemmas. No priority claim or formal verification.

Let $P$ be a maximum triangle packing of size $k$ with exactly two exceptional owners $T,U$. Then $\tau(G)\le 2k$. If the sealed edges of every unit of this packing form a matching, then $\tau(G)<2k$.

In particular, together with the conclusions for zero and one exceptional owners, every maximum packing of either type of first failure has at least three exceptional owners.

## Four additional payments

A page of $T$ is a triangle on one edge of $T$ with the other two edges in $R$, and likewise for $U$. Each owner and its pages have a cover of size at most two containing any one prescribed edge of the owner. Indeed, when just one base is active take it and the prescribed edge. With a common tip take the prescribed edge and its opposite in the four-clique. With no pages take the prescribed edge alone.

If $T,U$ are vertex-disjoint, this covers all triangles outside $R$. Otherwise write $T=abc,U=ade$. The other triangles outside $R$ have the form $aij$ with $i\in\lbrace b,c\rbrace , j\in\lbrace d,e\rbrace$. Call the four possible edges $ij$ cross edges. If one is missing, prescribe the two spokes from $a$ to the endpoints of its complementary cross edge. These meet all the other cross triangles. If all four cross edges exist, the two pages $bcd,bce$ have different tips. Thus all pages of $T$ are on $bc$. Likewise all pages of $U$ are on $de$. Pay $bc,de,ab,ac$. The unit covers and four additional payments thus suffice in all cases.

## Excluding equality under the sealed matching hypothesis

Assume $\tau(G)=2k$. A shared edge paid for by two unit covers saves one payment. The four additional payments need no prescribed unit edges, so there can be no overlaps along edges.

We use the exposure argument of the [working paper shared by Ruilin Shi](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7595-L7639). All unit exposures touch marked vertices in $S=V(T)\cup V(U)$, since every triangle of $R$ lies in a unit. Each unit meets each owner in at most one vertex. Three unmarked vertices would therefore give a triangle of sealed edges. Hence any unit has order four, with one vertex $b$ from $T$ alone, one from $U$ alone, and two unmarked vertices $x,y$. The edge $xy$ is sealed, so $bx,by$ must both be exposed. These exposures must use deleted edges $bs,bt$ from $T$. If $s=t$ then $sxy$ is a triangle of $R$ outside this unit on the edge $xy$, which is impossible. But $s\ne t$ gives pages on different bases of $T$ with distinct tips $x,y$, contradicting the tip lemma.

Thus there are no units, $k=2$, and every edge of $R$ is unused. In particular the intersecting case must have some cross edge missing, or else the two owners would already form a five-clique unit. Each owner has at most one active base, since pages on multiple bases would give a four-clique unit. Vertex-disjoint owners now need at most two payments. In the intersecting case, if either owner has no pages or only a base at $a$, pay both its spokes at $a$ and one edge on the other owner, including its active base if any. This costs at most three and covers every cross triangle. To need four payments both active bases must therefore be $bc,de$. The cross edges must contain a matching of size two, since otherwise one spoke meets all cross triangles in addition to paying $bc,de$. Pack the two corresponding cross triangles. Any page with tip outside $S$ could be appended, as both $bc$ and $de$ are free. Thus every triangle lies on $S$, which is missing an edge. Take a partition into a triple and a pair with the missing edge inside the triple. At most three internal edges cover all triangles. This contradicts equality.

This first-failure conclusion overlaps with the subject of [Shi’s analysis of two prescribed triangles](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7595-L7639). The argument here permits a residual with overlapping units and uses the exceptionality of the given two owners.
