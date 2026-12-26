# Independent review of exterior packings at sealed four-cliques

Agent-assisted open review for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. I reviewed the [draft](square.md) with SHA-256 prefix 81505aa65b77. **The local arguments and cost arithmetic pass. The proposed condition for a factor-two cover is vacuous for every nonempty maximum packing.** I give the obstruction below. This new obstruction needs separate review. No Lean or Rocq check or priority claim.

The question in [Tuza (1990)](https://doi.org/10.1007/BF01787705) asks whether one can hit all triangles with at most twice the largest number of edge-disjoint triangles. I checked the issue's transcription against [the standard formulation](https://mathworld.wolfram.com/TuzasConjecture.html). The publisher returned HTTP 503 during this review. The draft assumes a finite simple graph, $p$ edge-disjoint four-cliques with both chosen diagonals sealed, and a **maximum** packing $P$ of $b$ triangles, each outside every chosen clique. A maximal packing alone would not justify the extensions below.

## Checks on the submitted proof

An exterior triangle cannot use a diagonal or two sides of one square. If two exterior triangles share a physical edge and use opposite sides, that edge joins two vertices of the same square, making both triangles internal. Contacts through two opposite pairs in different squares would require two common vertices of those squares. These observations justify the simple subcubic contact graph $D$ on $P$. If neither opposite pair in a square is fully occupied, the two available adjacent sides and their unused diagonal give a face. The faces for different squares never contend for edges.

In a four-clique component of $D$, the four corresponding triangles are vertex-disjoint. Two opposite-side triangles could meet only at an outside tip, which would complete a sealed diagonal to a forbidden triangle. Hence its six links use six different squares, and another exterior triangle can use at most one of these six resources. The remaining components admit three colors by [Brooks's theorem](https://doi.org/10.1017/S030500410002168X), with maximum degree at most two handled greedily.

The maximal extension preserves a surviving member of each exceptional component. The one-resource restriction just proved means that every failed extension avoiding used resources meets a critical mark in at least one component. For $j=0,1,2,3$ used links, the mark counts are $0,2,5,6$. Only $j=0$ can incur uncovered-member payments. Each member then sees three independent orientations. Different components can share a square, but linearity of expectation suffices. If $J$ is the sum of the $j$ values, exactly $3a+3r-J$ used resources lie outside the exceptional links. Adding $c/2+9J/4$ and using $J\le3r$ gives the claimed cost bound $2p+c/2+3a+27r/4$. The draft's arithmetic from this point is valid.

## Why the proposed threshold cannot occur

Write $c$ for the number of four-clique components, $U$ for the other vertices of $D$, $u=b-4c$ and $x=b-p-c$. Call a resource exceptional if it represents a link of a four-clique component. Let $w$ and $z$ count squares with zero and two exceptional resources respectively. Counting the $6c$ exceptional resources gives $z-w=6c-p$.

Build a multigraph on the exceptional components, with an edge for each square counted by $z$. It has no loops because a component uses six distinct squares. Its maximum degree is at most six. A maximal matching of size $h$ has $z\le11h$, since every edge meets a matched edge and a matched edge meets at most eleven edges including itself.

Take any independent set $A$ in $D[U]$. For each matched edge retain both members incident to its resource in each of its two components. Retain one member per unmatched component and all of $A$. These triangles belong to $P$ and are physically edge-disjoint. The only doubly occupied resources are on the $h$ matched squares. Add a face in every other square. Maximal size gives

$$
b\ge |A|+c+2h+p-h,\qquad x\ge |A|+h.
$$

Choosing a largest color class gives $g=3(x-h)-u\ge0$. Substitution now gives

$$
12b-17p=6g+w+(11h-z)+7h\ge0.
$$

Equality forces $g=w=h=z=0$. Every square then has exactly one exceptional resource. Each color class of $D[U]$ has size $x=u/3$, since each is independent and none can exceed $x$. If $b>0$ then $u=9b/17>0$.

Pick $t\in U$. One of the two other colors has at most one neighbor of $t$, since $\deg_D(t)\le3$. Retain that entire color and $t$. With zero neighbors this already contradicts the bound on independent sets. With one neighbor, their link uses the nonexceptional resource of a square $S$. Retain both members incident to the exceptional resource of $S$ and one member of each remaining exceptional component. No other resource is doubly occupied. Adding a face in each square except $S$ gives $x+1+c+1+p-1=b+1$ triangles, again impossible.

Thus **$17p<12b$ whenever $b>0$**. When $b=0$, the graph has no triangle, so $p=\tau(G)=0$. The draft's cover implication gives no new case of Tuza's inequality. Retain the packing bound and treat the cover calculation as a method whose threshold still needs improvement.

## Reproduction

Using Python 3.13.5 with assertions enabled, I ran the following in the review directory.

~~~sh
python3 -B check.py
python3 -B square-audit.py
~~~

The [submitted check](check.py) and [independent audit](square-audit.py) passed. The audit tests all 16 occupancy patterns, both orientations for each mark pattern, all 64 link subsets and all 64 orientations for each admissible subset. There are $1,6,12,4$ admissible subsets at the four sizes. It checks the budget through $b=1000$ by maximizing over the allowed interval, covering 990,478 parameter triples. It also compares the coefficients of the two linear identities without a size cutoff. These are checks of local counts and algebra. The matching extension and equality contradiction are proved above.
