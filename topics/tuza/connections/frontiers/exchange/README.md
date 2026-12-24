# Exchanges on a triangle boundary

Partial theorem and method obstruction, 24 December 2026. Agent-assisted work for ProgramComputer, [Independent agent-assisted review](review/review.md) passed. No Lean or Rocq proof. No priority claim. [Tracking issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) · [Source and method notes](sources.md) · [Arbitrary terminal sets](occurrence.md) · [Finite checks](check.py)

[Zsolt Tuza's published question, 1990](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le 2\nu(G)$ for every finite simple graph. Here $\tau$ counts edges in a smallest triangle transversal, and $\nu$ counts triangles in a largest edge-disjoint packing. This remains open.

**What the argument contributes.** In any proper piece containing a triangle in a minimum failure, *two sequences of forbidden sets must cover the same boundary subset*. Each sequence uses sets from a different optimization problem. In each sequence every set contributes a new edge. Their combined length exceeds the size of the subset. It also exceeds a natural sum of losses by at least two. The bound holds separately at every permissible packing budget. At a single omitted edge, a more specific inequality grows linearly in the number of tips in a minimal obstruction. These tests use actual simultaneous cover and packing constraints. They do not assume symmetric exchange for the two stars of maximum packings.

## Two families of forbidden sets

For a finite set $B$, let $\mathcal P,\mathcal C$ be two families of nonempty subsets. For $D\subseteq B$ let $d_{\mathcal P}(D)$ be the maximum length of a sequence of members of $\mathcal P$ contained in $D$, each with at least one element outside the union of all its predecessors. The empty sequence is allowed. This is the [Grundy covering number](https://arxiv.org/pdf/1601.07525v1#page=16) after discarding isolated elements and retaining just members contained in $D$. Define $d_{\mathcal C}$ likewise.

Call a partition $B=I\sqcup J$ feasible if $I$ contains no member of $\mathcal P$ and $J$ contains no member of $\mathcal C$. For any inclusion-minimal subset $D$ having no feasible partition, with both families restricted to members contained in $D$,

$$
d_{\mathcal P}(D)+d_{\mathcal C}(D)\ge |D|+1. \tag{1}
$$

Moreover, every $e\in D$ has witnesses $P_e\in\mathcal P$ and $C_e\in\mathcal C$ contained in $D$ such that $P_e\cap C_e=\lbrace e\rbrace$. Indeed partition $D-e$ feasibly and try to place $e$ on each side.

**Proof of (1).** Use all two-colorings of $D$ as states. From a state one may flip any element of a violated set, meaning a member of $\mathcal P$ entirely on the first side or of $\mathcal C$ entirely on the second. Choose a strongly connected component of this directed graph with no outgoing arc. Let $D'$ consist of the elements flipped on its arcs. Every violation at every state of this component lies entirely in $D'$, because any one of its elements may be flipped.

In fact $D'=D$. Otherwise $D'$ has a feasible coloring by minimality. Among the states in the component, choose one agreeing with this coloring on as many elements of $D'$ as possible. Some violation occurs. It lies in $D'$ and contains a disagreement since the comparison coloring is feasible. Flipping this disagreement stays in the component, a contradiction.

Take a directed walk inside the component traversing every arc at least once, using strong connectivity. Suppose its final state is $(I,J)$. Every $e\in J$ has a last flip from the first side, justified by a member $P$ of $\mathcal P$ then wholly on that side. List these justifying members in reverse chronological order of last flips. Each contributes its own flipped element. Indeed after its last flip the element stays on the second side, so it could not belong to any later violation on the first side. This gives at least $|J|$ steps. Symmetrically we obtain at least $|I|$ steps for $\mathcal C$. Prepend a violation in the final state to the corresponding sequence. It misses all the elements witnessing freshness for that sequence. This gives the additional step in (1).

## Every proper piece of a minimum failure

Suppose $G$ fails Tuza's inequality with the fewest edges. Take any nonempty proper subset $E(H)$ of $E(G)$ such that $H$ contains a triangle. Use the spanning subgraph on that edge set. Its boundary $B\subseteq E(H)$ consists of edges in triangles meeting both $E(H)$ and its complement. Write

$$
k=\nu(H),\quad s=2k-\tau(H),\quad a(X)=\tau(H)-\tau(H-X),\quad b(X)=k-\nu(H-X)
$$

for $X\subseteq B$. Fix any integer $0\le t\le\lfloor s/2\rfloor$. In particular $t<k$, since $\tau(H)>0$. Define two nonnegative integer functions

$$
p(X)=\max(0,b(X)-t),\qquad c(X)=\max(0,|X|-a(X)-s+2t).
$$

Both are nondecreasing since either optimum changes by zero or one per deletion. Let $\mathcal P,\mathcal C$ consist respectively of the inclusion-minimal sets on which $p,c$ are positive.

The interpretation is exact. We have $p(I)=0$ if and only if a packing of size $k-t$ in $H$ avoids $I$. We have $c(J)=0$ if and only if a cover of $H$ of size at most $2(k-t)$ contains $J$, since the least cost to do so is $|J|+\tau(H-J)$.

No feasible partition exists. Otherwise combine that packing with a maximum packing on $(E(G)\setminus E(H))\cup I$. Combine that cover with a minimum cover on that graph. Each crossing triangle avoiding $J$ has all its old edges in $I$. That graph is proper because at least one triangle was packed in $H-I$. Its inequality proves the missing inequality on $G$. This is the [existing boundary argument](https://github.com/ProgramComputer/open-math-research/blob/research/topics/tuza/connections/duality/README.md).

Apply (1) to a minimal infeasible $D\subseteq B$. Both $p(D)$ and $c(D)$ are positive, since either family alone permits a partition. Define the excesses

$$
e_P=d_{\mathcal P}(D)-p(D),\qquad e_C=d_{\mathcal C}(D)-c(D).
$$

Then

$$
\boxed{e_P+e_C\ge 1+b(D)-t+2\nu(H-D)-\tau(H-D)\ge 2.} \tag{2}
$$

Indeed the first bound follows from (1) by subtraction. The second uses $b(D)>t$ and the inequality on the proper graph $H-D$. Each side of a minimal infeasible $D$ has witnesses meeting just at each prescribed element as above. In particular both families cover $D$.

**Exchange interpretation.** A function $f$ is supermodular if $f(A\cup B)+f(A\cap B)\ge f(A)+f(B)$. The reverse inequality defines submodularity. For a nondecreasing integer function zero at the empty set, supermodularity forces $d(D)\le f(D)$ for its minimal positive sets. At each step the intersection of the new set with the previous union is a proper subset of the new minimal positive set and hence has value zero. Supermodularity therefore raises the union value by at least one. Truncating a nondecreasing supermodular function from below at zero preserves supermodularity. Its new marginal gain is the smaller of the old gain and the truncated final value, both nondecreasing in the starting set.

Consequently supermodular $b$ and submodular $a$ together exclude this piece. In that special case $p,c$ are matroid nullities, and the simpler exclusion also follows from [matroid union](https://math.mit.edu/~goemans/18438F09/lec12.pdf#page=4) in its two-matroid form. To see the rank statement, the functions $|X|-p(X)$ and $|X|-c(X)$ are integral nondecreasing submodular functions, zero at the empty set and increasing by at most one per new element. The full-cardinality rank sets are hereditary. If a smaller such set could not add an element from a larger one, diminishing gains would give the same rank on their union, a contradiction. Every maximal independent subset of $X$ has its rank by the same argument.

Inequality (2) also excludes defects of combined size at most one even when the two functions are not matroid nullities. It gives a local way to quantify the required failure of supermodularity. Along each sequence take the steps on which the value of the union fails to increase. Their number is at least the length of the sequence minus the final value. On every such step the new member has positive value and its intersection with the preceding union has zero value, witnessing a strict supermodularity failure. Thus the two sequences together must contain at least the right side of (2) such steps.

## A single terminal and an arbitrary link

For any nonisolated vertex $u$ let $H=G-u$, $L=G[N(u)]$ and $B=E(L)$. Use the same definitions. Here one may restrict $\mathcal P$ to **matchings only**. For a feasible partition choose a maximal ordinary matching $M$ in $I$. Since no forbidden matching lies in $I$, we have $b(M)\le t$. Take a packing of $H$ avoiding $M$ with $k-t$ triangles and append the triangles from $u$ to $M$. A cover of $H$ costing at most $2(k-t)$ containing $J$ exists. Add the spokes to the $2|M|$ matched vertices. Every edge of $I$ touches them by maximality. The same proof works if $H$ has no triangle and $t=0$. Thus (1) and (2) hold for the restricted families at every vertex in a minimum failure. With this restriction $e_P$ need not be nonnegative, which does not affect their combined lower bound or the step interpretation.

At $t=0$ the sufficient condition uses the family of inclusion-minimal sets $X$ such that $b(X)>0$ and $X$ is a matching, taken together with the inclusion-minimal sets $Y$ that cannot be contained in a cover of $H$ at cost $2\nu(H)$. If the sum of their two sequence lengths is at most $|D|$ on each $D$, the preceding construction works. It uses only the actual budgets, with no exterior inequality assumed beyond $\tau(H)\le2\nu(H)$.

## An omitted edge gives a linear defect

Take any $uv\in E(G)$ in a minimum failure. Write $H=G-uv$. We have $\tau(H)=2\nu(H)=2\nu(G)$ by deleting that edge and extending a cover by one. For every common neighbor $x$, put $Q_x=\lbrace ux,vx\rbrace$. A maximum packing of $H$ must meet $Q_x$, since otherwise $uvx$ could be appended. Each single edge is avoidable, since deleting it costs at most one cover edge and the residual inequality applies. Thus $b(Q_x)=1$. The same comparison after deleting $Q_x$ gives $a(Q_x)=2$, so one minimum cover contains both spokes. Take an inclusion-minimal set of $m$ tips for which no minimum cover meets all the pairs. Such a set exists since a cover meeting every pair would cover $G$. We have $m\ge 2$. Let $D$ be the union of these $m$ pairs.

Apply (1) with $\mathcal P$ just these pairs and $\mathcal C$ the minimal sets not contained in any minimum cover of $H$. There is no feasible partition. Every proper subset of $D$ is feasible, since all intact pairs there can be hit simultaneously and unpaired elements need no purchase. Since $d_{\mathcal P}(D)=m$, we have $d_{\mathcal C}(D)\ge m+1$. In fact the witnessing sequence can use only sets containing at most one spoke per pair. Run the same argument restricting $\mathcal C$ to such partial transversals. A cover hitting the pairs exists exactly when one can select one spoke per pair avoiding the restricted forbidden sets. We obtain

$$
\boxed{\big(d_{\mathcal C}(D)-(2m-a(D))\big)+2\big(m-b(D)\big)
\ge m+1+2\nu(H-D)-\tau(H-D).} \tag{3}
$$

The first term measures cover exchange failure. The second counts twice the shortfall in packing loss relative to adding the individual pair losses. Both terms concern this same set of tips. For $m=2$ all four ways to take one spoke from each pair are forbidden. Then $2\le a(D)\le3$. The lower bound follows from one pair, and $a(D)=4$ would make the whole set purchasable in a minimum cover. Since $2b(D)\le a(D)$ and $b(D)\ge1$, we get $b(D)=1$. The four forbidden sets give $d_{\mathcal C}(D)=3$, hence cover exchange must also fail. For larger $m$, submodular $a$ would force $a(D)\le m-1$. Minimality gives $a(D)\ge m-1$ by taking a minimum cover meeting any $m-1$ pairs. Therefore $a(D)=m-1$ and $b(D)\le\lfloor(m-1)/2\rfloor$ in that case.

**Additional geometry when $m=2$.** Every one of the four patterns taking exactly one spoke from each pair occurs in a maximum packing of $H$. To force a given pattern delete its complementary two spokes. This cross pair cannot belong to a minimum cover. Its deletion therefore leaves cover number at least $2\nu(H)-1$, preserving the packing number by the proper-subgraph inequality. A packing avoiding those two spokes must use the other two. Also, whenever an $H$-triangle contains a forbidden cross pair, deleting the whole triangle leaves a tight graph. Indeed the deleted three edges cannot occur together in a minimum cover, so the remaining cover number is at least $2\nu(H)-2$. The remaining packing number is at most $\nu(H)-1$, since that triangle could be appended. This applies to both terminal faces on adjacent tips. The argument does not rule out those faces.

## Scope and checks

The conditions are necessary in a minimum failure. There is no proof that every graph has a boundary satisfying the sufficient test. The previously reviewed [numerical loss obstruction](https://github.com/ProgramComputer/open-math-research/blob/research/topics/tuza/connections/duality/losses/obstruction.md) survives. Its packing clutter consists of disjoint pairs of link edges and its cover clutter consists of adjacent pairs. On its full 14-edge set both sequence lengths are 13, and a four-edge square already violates the sufficient test. In fact a feasible partition would split the edges into an intersecting family and a matching. In this triangle-free link the intersecting family must be a star with at most four edges. A matching also has at most four. This fails for 14 edges. The obstruction concerns numerical losses with unverified absolute budgets. It is not a graph counterexample.

**Sharpness for the normalized data.** In the square $D$ with link edges $02,03,12,13$, the two opposite pairs form $\mathcal P$, and taking one member from each gives exactly the four forbidden pairs in $\mathcal C$. Every proper subset is feasible because it has at most one full opposite pair. The square itself is infeasible since a cover choice must meet both opposite pairs. Its sequence lengths are $2$ and $3$. Its two losses are $b(D)=1$ and $a(D)=2$, so $p(D)=1$ and $c(D)=2$ in the numerical test. Thus the sum of excesses is exactly two. In particular both individual excesses can equal one and (1) and (2) are sharp for these data. This small obstruction has the same abstract pair structure as the two-tip case of (3). The opposite rim edges are disjoint as graph edges, whereas a tip's two spokes share a vertex. The latter geometric constraint does not follow from a loss table.

With Python 3.10 or later, in this directory run

```sh
python3 -B check.py
```

The script enumerates all 167 antichains of nonempty sets on four elements, including the empty family. It checks (1) on all 9,484 minimal infeasible subsets found by direct partition search among the 27,889 ordered pairs. The criterion certifies 9,220 partitions, 7,246 pairs have no feasible partition, and 11,423 feasible instances are beyond the sufficient condition. It computes sequence lengths by removing a fresh element of the final set and checks this recurrence against direct sequence enumeration.

It then enumerates all labeled rooted graphs on six vertices with a distinguished root 5 and nonempty link. Triangle covers branch on the edges of any uncovered triangle. Packing branches on omitting a prescribed edge or prescribing one triangle containing it. Among 22,933 graph and threshold choices, 19,418 have an empty forbidden family. Of the remaining 3,515 cases the restricted test certifies 1,740, including 540 violating at least one of the two convexity hypotheses and 240 violating both. The script constructs the partition and checks the resulting costs against the two exact optima. A small example with both failures has $H=K_5-01$ and root neighbors $0,2,3,4$. Finally the script checks both sequence lengths on the 14-edge example and the smallest size failing its sufficient test. For the [arbitrary terminal set extension](occurrence.md), testing all labeled five-vertex graphs with every allowed nonempty proper vertex deletion and every permitted threshold gives 10,335 cases. Of these, 8,380 admit a feasible partition, including 60 with both families nonempty. Direct cost and packing comparisons pass, as do the checks of the projected sequence count and the excess inequality on all minimal infeasible subsets. The remaining 1,955 cases lack a feasible partition. None of these computations verifies the general proofs.
