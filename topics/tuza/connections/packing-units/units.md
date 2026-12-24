# Clique structure relative to one maximum triangle packing

24 December 2026. [Independent review](units-review.md) passed. No formal verification or priority claim. The [general Tuza conjecture](https://doi.org/10.1007/BF01787705) remains open.

## Scope and definitions

Fix a maximum packing $P$ of $k$ edge-disjoint triangles in a finite simple graph $G$. Its members are called owners. An edge outside $E(P)$ is unused. The unused edges form a triangle-free graph because a triangle of unused edges would enlarge the packing.

A clique is a unit if it satisfies one of the following two conditions. A clique of the indicated size alone need not be a unit.

* A four-clique has one owner and three unused edges.
* A five-clique has two owners and four unused edges.

An owner in no unit is exceptional. Let $r$ be the number of exceptional owners, $D$ their union of edges, and $R=G-D$. A clique edge is exposed in $G$ if a triangle outside the clique uses it. Otherwise it is sealed. A graph is classified when the edge support of each component of its triangles under edge-sharing adjacency is a four-clique or a five-clique. Edges on no triangle do not matter.

We prove the following statements.

1. In any graph, no owner belongs to two units. Every triangle of $R$ lies in a unit.
2. Suppose $\tau(G)\ge2k$, and the sealed edges in each unit form a matching. If $G$ is unclassified then

$$
r\ge2,\qquad k\le 5r+\lfloor 9r^2/4\rfloor.
$$

Here $\tau$ is the minimum number of edges meeting all triangles. The hypotheses hold for both an edge-minimal strict failure of Tuza's inequality and a first failure of the joint assertion of the inequality and classification at equality. We prove the needed facts below.

For these cliques the stated numbers of owners are maximum packing sizes. Two distinct faces of a four-clique share an edge. Three packed triangles of a five-clique would leave one edge unused, which is impossible since all unused degrees would be even. The minimum covers have sizes two and four by Mantel’s bound on the remaining triangle-free graph. Opposite edges in the four-clique and a partition into a triple and a pair in the five-clique attain the bounds.

## Units do not compete for owners

For a packed triangle $abc$, a different triangle meeting the packing in just $ab$ has the form $abx$. Two such alternatives on different bases and with different tips would replace one packed triangle by two. Thus a four-clique unit determines a unique tip and precludes any other unit at this owner. Indeed it supplies alternatives on all three bases, while a five-clique unit with owners $abc,ade$ supplies two alternatives $bcd,bce$ on the base $bc$.

Two five-clique units on $abc$ must therefore have their second owners centered at the same vertex, say $a$. Different second owners $ade,afg$ have four distinct tips since the packed triangles are edge-disjoint. Replace these three owners by

$$
abd,\quad cde,\quad acf,\quad bfg.
$$

The four are edge-disjoint and use only old owner edges and unused edges. This contradicts maximal cardinality. Hence the units partition the nonexceptional owners. Distinct units can share only unused edges. Their common vertex set has size at most two since three common vertices would give an unused triangle.

## No exterior triangle survives

Suppose there were a triangle $T$ in $R$ outside every unit. It uses at least one packed edge. Each unit contains at most one edge of $T$, since two would put all three vertices inside. Thus the packed edges of $T$ belong to one, two or three different units. In each of these units we wish to avoid that prescribed edge while retaining the same number of packed triangles.

Any two of the involved units meet at the common vertex of their prescribed edges. If the units share an edge, that edge is therefore incident to both prescribed edges. The graph recording shared edges on these at most three units can be oriented with outdegree at most one by restricting a cyclic orientation on three vertices. At each unit also forbid its outgoing shared edge, if any.

A maximum packing of a four- or five-clique can avoid two incident edges. On four vertices take the face opposite their common endpoint. On five vertices call the forbidden edges $01,02$ and pack $034,123$. Pad a single forbidden edge by an incident edge if necessary. These new packings avoid all of $T$. They are disjoint from one another by the orientation, and from the unchanged packing by the definition of units. Adding $T$ now increases the packing size. This proves the first statement.

## Cover savings

Every unit admits a cover of cost twice its number of owners containing one prescribed edge. Take two opposite edges in a four-clique. In a five-clique take the edges internal to the parts of a split into three and two vertices, keeping the prescribed endpoints together. The union of these covers meets every triangle of $R$. Hence at most $r$ units of cost can be saved by repeated purchases, since

$$
2k\le\tau(G)\le3r+\tau(R)\le 3r+2(k-r).
$$

When $r=0$, any shared edge permits a saving and is impossible. All triangles are then internal to edge-disjoint units, which gives classification.

## A single exceptional owner cannot suffice

Suppose $r=1$ with exceptional owner $T$. Each unit meets $V(T)$ in at most one vertex since none of its edges belongs to $D$. All exposures from restoring $T$ touch that vertex if present. Every exposure already in $R$ occurs on a shared edge by the first statement.

Suppose first that there is at least one unit. Each unit must therefore have at least two different shared edges. Indeed, among three clique vertices outside $T$ at least two of their three edges must be exposed, since the sealed edges form a matching. No graph edge is shared by three units, and there cannot be two disjoint pairs of units sharing edges. Either would save two cover payments. The simple graph of overlapping units thus has minimum degree at least two and no two disjoint edges. It must be a triangle. To see this, start with an edge $uv$ and outside neighbors of both ends. They must coincide. Any further edge would be disjoint from one edge of this triangle.

Every unit in this triangle is a four-clique meeting $T$. Otherwise it contains four vertices outside $T$, and their six edges require at least four exposures. In each unit the two shared edges lie among the three vertices outside $T$, so they meet. Thus the three pairwise shared edges are distinct and pairwise incident. They are unused and cannot form a triangle. Hence they form a star. Its three tips form another triangle in $R$ because each pair is in a common unit. This triangle lies in none of the three units, since containing all three tips would also include the third shared edge at the star center. This contradicts the first statement.

For the possibility $P=\lbrace T\rbrace$, all graph triangles pairwise intersect in edges. A common edge would give $\tau\le1$. Otherwise take two triangles $abc,abd$ and a third missing $ab$. The third must be $acd$ or $bcd$, giving the whole four-clique. No triangle outside it can meet every face. Hence the graph is classified, as required.

## The number of exceptional owners

Give each unit $Q$ capacity $w_Q$ equal to its number of owners. A minimum cover of $Q$ can include any $w_Q$ prescribed edges. For $K_5$ two incident edges fit in the triple of a partition into a triple and a pair. Two disjoint edges can be placed one in each part. For $K_4$ only one edge is prescribed.

Process each edge shared by at least two units, in any order. If it belongs to $s\ge2$ units that have not yet exhausted their capacity, prescribe the edge to all $s$ of them. This saves $s-1$ cover payments at a cost of $s$ prescriptions. The total number $t$ of prescriptions is therefore at most $2r$. Write $m$ for the number of saturated units at the end. Then $m\le t$. Each saturated unit has just two unused edges not prescribed to it, since a four-clique has three unused edges and a five-clique has four.

Two unsaturated units can share only an edge prescribed to both. Moreover an unprescribed edge of an unsaturated unit which also belongs to a saturated unit must be unprescribed to that unit too. Indeed the unsaturated unit was available when the edge was processed. Thus if $h_Q$ counts the unprescribed shared edges of each unsaturated unit, we have $\sum h_Q\le 2m$.

Call a vertex marked if it belongs to an exceptional owner. In an unsaturated unit $Q$, let $a_Q$ count the marked vertices, $j_Q$ the prescribed edges and $b_Q$ the unprescribed edges joining marked vertices. Then

$$
w_Q\le j_Q+\frac{h_Q}2+b_Q.
$$

To see this, first let $h'_Q$ count shared edges with both endpoints unmarked, including prescribed ones. Among the $|Q|-a_Q$ vertices outside the exceptional owners every exposure comes from a shared edge. On $s$ such vertices there are at least $\binom{s}2-\lfloor s/2\rfloor$ shared edges. For a four-clique this gives at least two when $a_Q\le1$. For a five-clique it gives at least four when $a_Q\le1$ and at least two when $a_Q=2$. Thus $w_Q\le\binom{a_Q}2+h'_Q/2$. Each prescription removes at most one unit from this right side when only unprescribed edges are counted, proving the bound.

Select $\min(b_Q,w_Q)$ unprescribed edges joining marked vertices in each unsaturated unit. The displayed inequality still holds with this count in place of $b_Q$. These edges are distinct across units and form a triangle-free graph. Any triangle of them would be in $R$, and hence in one unit by the first statement. An unsaturated unit contains at most two selected edges, since it cannot contain any selected by another unsaturated unit. A saturated unit can contain selected edges only among its two unused edges with no prescription. Thus a triangle is impossible.

There are at most $3r$ marked vertices. Mantel's inequality gives at most $\lfloor 9r^2/4\rfloor$ selected edges. For completeness, if a triangle-free graph on $n>0$ vertices has $q$ edges, the degree sum across any one edge is at most $n$. Summing gives $\sum_v d_v^2\le nq$, whereas Cauchy–Schwarz gives $\sum_v d_v^2\ge4q^2/n$. The bound also holds for $n=0$. Since each saturated unit has used all its capacity, summation over all units now gives

$$
k\le r+t+m+\lfloor9r^2/4\rfloor\le 5r+\lfloor9r^2/4\rfloor.
$$

For a first strict failure at most $r-1$ payments can be saved, so the same proof gives $k\le5r-4+\lfloor9r^2/4\rfloor$.

## Checking the hypotheses for the two notions of first failure

In a first strict failure, every proper edge restriction satisfies Tuza. Suppose $ab,ac$ are sealed in a four-clique $abcd$. Delete $abc$, then cover the lost triangles using $bc,ad$. A packing on the residual can append $abc$, contradicting strict failure. For a five-clique $abcde$ delete $abc,ade$ and cover all lost triangles with $bc,ad,ae,de$. Those four edges cover the whole five-clique and every deleted edge with a possible outside triangle. A residual packing can append both deleted triangles, again impossible.

The joint assertion requires both the inequality and classification whenever equality holds. A first joint failure violates this assertion but satisfies it on every proper edge restriction, with isolated vertices discarded. Here we use the preliminary and sealed-edge arguments from [Ruilin Shi, *Triangle packing, covering and the equality case at bounded maximum average degree*, source at commit 1a37944](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L142-L244) and [the opening of his near-triangle proof](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2490-L2526). His report is unrefereed. We give the relevant local proofs to specify the inputs independently of his numerical bounds.

Let $G$ be a first joint failure. For any triangle $T=abc$, put $F=G-E(T)$. Then

$$
2k\le\tau(G)\le\tau(F)+3\le2\nu(F)+3\le2k+1.
$$

Thus $\nu(F)=k-1$. If $\tau(F)=2k-2$, then $F$ is classified. An outside triangle on a base of $T$ needs two edges in $F$ through its tip. Two different bases cannot have outside triangles with different tips. Otherwise these triangles are edge-disjoint, and every clique component in $F$ meets at most one vertex of $T$. Hence the required edges in any clique are at most two incident edges, avoidable by a maximum packing there. This would give $k+1$ triangles. At least two bases must have outside triangles since otherwise paying one base suffices. It follows that all outside triangles on the bases have the same tip $x$, and all three spokes to $x$ exist. If any spoke is in a triangle of $F$, use a minimum cover there containing that spoke and add the opposite base. This costs only $2k-1$. Otherwise $abcx$ forms a whole triangle component. Together with $F$ this yields classification and equality, a contradiction. Consequently $\tau(F)=2k-3$ and $\tau(G)=2k$. Two adjacent sealed edges of a four-clique are now impossible by the same two-edge cover as above.

Here is the small auxiliary fact for five-cliques. No four- or five-clique $Q$ can have all its exposures covered by a minimum cover of $Q$. Otherwise deleting the edges of $Q$ leaves a classified graph $J$ with $\nu(J)+\nu(Q)=k$, by adding the two covers and packings and comparing with $2k$. If there is an outside triangle using a clique edge, the packing inside $Q$ can avoid this edge. The other two edges of the triangle are an incident pair avoidable in $J$. This would augment. In the absence of such triangles $G$ is classified.

Finally suppose $ab,ac$ are sealed in a five-clique $abcde$. Delete $abc,ade$. The four payments $bc,ad,ae,de$ show by equality that the residual is classified. At least one of $bd,be,cd,ce$ is exposed in $G$, since otherwise those same four payments cover all exposures and give the excluded situation for the clique. Say $bd$ is exposed. The residual clique component on $bd$ meets the five-clique in just $b,d$, because every third member there would require a deleted edge. A new exposure on another edge of this component must use $bx$ or $dx$ with $x$ outside the five-clique, and a deleted edge at $b$ or $d$. If $x$ is adjacent to $a$, then $ab$ is exposed. If adjacent to $c$ or $e$, then $xdc$ or $xbe$ is in the same residual component. All cases are impossible. Thus only $bd$ can be exposed on this component, again contradicting the auxiliary fact.

## An unconditional corollary

If even one maximum packing has at most one exceptional owner, then $\tau(G)\le2k$, without assumptions on sealed edges. At $r=0$ the unit covers suffice. At $r=1$ a single shared edge saves one payment, so taking the unit covers and all three exceptional edges suffices. Otherwise the residual $R$ is classified. The one-triangle argument above applies directly. Two bases with different tips would augment, at most one active base costs just one, and a single common tip permits buying one spoke plus the opposite base. These cost at most two additional payments.

[Searches and finite checks](checks.md) · [Trees for either first failure](tree.md).
