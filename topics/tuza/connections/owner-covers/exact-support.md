# Alternating four-cliques with exact maximum packing support

26 December 2026 UTC. Proposed obstruction for the [Tuza investigation](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification or priority claim.

## 1. What fails even for a maximum packing?

For a finite simple graph $G$, let $\tau(G)$ be the minimum size of an edge set meeting every triangle and $\nu(G)$ the maximum number of edge-disjoint triangles. Let $B$ be the support of a packing, the set of edges it uses. Call the edges of $B$ blue and the other edges red. We consider a packing with no private page, meaning that every triangle meets $B$ in at least two edges. A triangle with exactly two blue edges is a **contact**. Join two contacts in $K$ if they share an edge of $G$.

One way to approach Tuza's conjecture for these packings is to try to show $2\tau(G)\le |B|+\alpha(K)$. For a maximum packing this would suffice, since $|B|=3\nu(G)$ and $\alpha(K)\le\nu(G)$. The [adaptive bound](adaptive.md) gives this stronger inequality for triangle-free $K$. The [parity argument](parity.md) also handles many families of alternating four-cliques. Below we use the maximum packing hypothesis itself and find the stronger inequality still fails.

**Theorem 1.** There is a sequence of graphs with maximum packings having no private page, each edge belonging to at most two contacts, and $K$ the disjoint union of $p$ four-cliques, such that $p\to\infty$ and

$$
2\tau(G)=|B|+(3/2+o(1))p.
$$

In fact a nonnegative edge weighting of total weight $\nu(G)$ gives each triangle weight at least one. Thus fractional packing also gives no increase over the chosen packing.

In these graphs $\alpha(K)=p$ and $p=o(\nu(G))$. Therefore the coefficient $3/2$ supplied by the independent cut is sharp even here. This is an obstruction to a method. The graphs have $\tau(G)/\nu(G)\to3/2$ and satisfy Tuza's inequality for all large members of the sequence.

## 2. How to force maximal cardinality

A **block** is a four-clique with two opposite red edges. Its four blue edges form a four-cycle. As in the [clique construction](reservoir.md), the graph has a set $V$ containing the blocks and a much denser blue clique $X$. Edges between the two sets are called links. No red edge will have a common neighbor in $X$.

The new feature is a way to pack **every** blue edge with a proof of optimality. We pair the links at each $x\in X$ and join the two other endpoints of each pair. These new edges inside $V$ will be called matching edges. A second operation puts each blue block edge in its own triangle with two more blue edges inside $V$, using a third vertex outside the block. Call these two edges auxiliary edges. Any accidental triangles or repeated edges within $V$ will be dealt with by deleting the few affected groups. We use the following weights.

| Edge | Weight |
| --- | ---: |
| Red block edge or matching edge | $0$ |
| Blue block edge or link | $1/2$ |
| Two auxiliary edges at a blue block edge | $1/2$ and $0$ |
| Edge of the clique $X$ | $1/3$ |

The pairing triangles, auxiliary triangles and a decomposition of the clique cover the blue edges exactly once. Their weights are one. A triangle with two links has weight at least one irrespective of its third edge. A contact in a block has weight one. These properties will certify the packing number.

The hard part is keeping the lower bound on $\tau$ after introducing all the matching edges. A link can now participate in many triangles with one edge in $V$. We prove an estimate on this reuse by counting edges in the neighborhoods of clique vertices before and after removing purchased links.

## 3. Specification of the example

Take a large integer $C$ and set $\epsilon=C^{-3}$. We use a second large integer $s$ and then let $h$ tend to infinity through powers of three. Put

$$
n=h^5,\quad t=h^4,\quad \lambda=s/h^2,\quad
m=t\lambda,\quad a=n\lambda,\quad k=t\lambda^2=s^2,\quad
q=nm=ta,\quad P=\lfloor q/C\rfloor.
$$

Here $|V|=n$, $|X|=t$ and $\lambda$ is a link probability. Thus $m$ is the expected number of links at a vertex in $V$, $a$ the corresponding mean in $X$, and $k$ the expected number of common clique neighbors of a pair in $V$. In particular $k=ma/n$ and $a^2=o(q)$. The latter inequality lets us absorb the cost of an unbalanced clique partition.

We describe a list of edges before a small deletion. Multiple occurrences in this list are counted separately. The **underlying graph** has just one edge for each pair appearing in the list. It is a simple graph. All estimates below referring to numbers of base edges use occurrences. The base edges are the following blue edges inside $V$.

* $4P$ blue edges of $P$ blocks.
* $8P$ auxiliary edges, two for each blue block edge.
* One matching edge for each pair of links in a pairing at $x$, over all $x\in X$. At most one link at each $x$ is unpaired.

The list also includes the $2P$ red block edges, all links, and the complete graph on $X$. Let $N_x$ be the set of neighbors of $x$ in $V$. For $S\subseteq V$ let $e(S)$ count the base edges with both endpoints in $S$. For any partition $V=V_1\cup V_2$ into disjoint parts write $\rho_i=|V_i|/n$.

**Lemma 2 (construction).** For every large $C$, with $s$ sufficiently large in terms of $C$ and $h$ sufficiently large in terms of both, there are lists as above with the following properties. The constants in $O(\epsilon q)$ and $O(\epsilon ka)$ are absolute. The $o$ terms are for $h\to\infty$ with $C,s$ fixed.

1. The sets $N_x$ have size $(1+o(1))a$ uniformly and $|N_x\cap N_y|\le 2a\lambda$ for $x\ne y$. For every $S\subseteq V$, $Y\subseteq X$ the number of links between them is $\lambda|S||Y|+o(q)$ uniformly. No red edge has a common neighbor in $X$.
2. The base edges satisfy, uniformly for every $S\subseteq N_x$ at every $x$,

$$
e(S)=(1+24/C)\frac{m}{2n}|S|^2+O(\epsilon k a).
\tag{1}
$$

3. For every $Y\subseteq X$ with $|Y|\ge(1/2-\epsilon)t$, all but $O(\epsilon q)$ base edges have at least $(1/2-2\epsilon)k$ common neighbors in $Y$.
4. For every partition of $V$, let $b$ be the sum of the following costs. Count each matching or auxiliary edge with its ends in the same part once. For each block count $2,3,4$ according as its split is $2+2,3+1,4+0$. Then

$$
b\ge \frac q2(\rho_1^2+\rho_2^2)+4P+11P/4-o(q).
\tag{2}
$$

5. Delete $o(q)$ occurrences to obtain a simple graph with the required triangles. In detail, one may discard whole blocks with their four auxiliary triangles, whole pairing triangles and the unpaired links. No clique edge is removed. In the resulting graph the only triangles inside $V$ are the faces of the remaining blocks and the auxiliary triangles.

The [probabilistic proof](exact-probability.md) supplies Lemma 2. The rest of this note deduces Theorem 1 from it.

## 4. A cut imposed by the clique

Work in the underlying graph of the full list. Fix a minimum triangle edge cover. Call its edges bought and the other edges kept. The kept graph is triangle-free. Write $b_0$ for the number of bought edge occurrences inside $V$, including both colors. The difference from the actual number of purchases there is at most $o(q)$ by Lemma 2(5).

Put $D=t^2/4-e_X$ where $e_X$ is the number of kept edges inside $X$. Choose a vertex of maximum degree in the kept graph on $X$ and let $X_1$ be its neighborhood there. Put $X_2=X\setminus X_1$. By [the clique calculation](reservoir.md#4-an-economical-cover-induces-a-partition), $D\ge0$, the sizes differ from $t/2$ by at most $\sqrt D$, and at most $2D$ edges between the parts are bought. Indeed $X_1$ is independent and summing degrees in $X_2$ gives $e_X+e(X_2)\le |X_1||X_2|$ with $e(X_2)$ here counting kept clique edges in $X_2$. Purchases inside $X$ cost exactly

$$
\tfrac12\binom t2+D-t/4 .
$$

Buying every edge outside $X$ and the edges inside two nearly equal parts of $X$ costs at most $\tfrac12\binom t2+O(q)$. Thus $D=O(q)=o(t^2)$ and $|X_i|=(1/2+o(1))t$.

Assign each vertex of $V$ to the part where it has more kept links, breaking ties arbitrarily. This defines $V_1,V_2$. Write $R_i$ for the number of bought links between $V_i$ and $X_i$, and $R=R_1+R_2$. We call them purchases on the assigned side.

**Lemma 3.** The total cost is at least

$$
\tfrac12\binom t2+q/2+b_0+R-O(\epsilon q)-o(q).
\tag{3}
$$

**Proof.** The total number of links is $q+o(q)$. By Lemma 2(1), the number on the assigned side is at most $q/2+a\sqrt D+o(q)$. For each $v\in V$ let $l_v,j_v$ count its kept links on the assigned and opposite sides, respectively. Every pair comprising one kept link of each kind needs a bought clique edge. Lemma 2(1) gives

$$
\sum_v l_v j_v\le 4a\lambda D .
$$

For vertices with $l_v<\epsilon m$, at most $\epsilon q$ links to the opposite side are kept in total because $j_v\le l_v$. The other vertices keep at most $4a\lambda D/(\epsilon m)=o(q)$ such links since $a\lambda/m=a/t\to0$. Thus link purchases cost at least $q/2+R-a\sqrt D-\epsilon q-o(q)$. Add the clique purchases and use $D-a\sqrt D\ge-a^2/4=-o(q)$. This proves (3). $\square$

## 5. Counting how many purchases one link can replace

Write $F_i$ for the base edges kept with both ends in $V_i$, and put $f=|F_1|+|F_2|$. Buying these extra edges would force at least the block costs in (2), by the [four-vertex table](reservoir.md#how-to-force-a-cut). Hence $b_0\ge b-f$.

**Lemma 4.** One has

$$
f\le (1+24/C)\sum_{i=1}^2(2\rho_i R_i-2R_i^2/q)
+O(\epsilon q)+o(q).
\tag{4}
$$

**Proof.** For each $x\in X_i$ put $S_x=V_i\cap N_x$. Write $T_x$ for the vertices in $S_x$ whose links to $x$ are kept and $r_x=|S_x|-|T_x|$. A kept base edge in $F_i$ with both ends in $S_x$ cannot have both ends in $T_x$. Summing the common-neighbor count of Lemma 2(3) over $F_1,F_2$ therefore gives

$$
(k/2)f\le \sum_{i=1}^2\sum_{x\in X_i}(e(S_x)-e(T_x))+O(\epsilon k q).
$$

Here the loss $2\epsilon k$ per tested edge costs $O(\epsilon kq)$ since there are $O(q)$ base edges. Apply (1) to both sets and use $ta=q$ to absorb the summed errors. The result is

$$
f\le \frac{1+24/C}{a}
\sum_{i=1}^2\sum_{x\in X_i}\big(2|S_x|r_x-r_x^2\big)+O(\epsilon q).
$$

We have $\sum_{x\in X_i}||S_x|-\rho_i a|=o(q)$ by applying Lemma 2(1) separately to the vertices with positive and negative deviations. Since $r_x\le (1+o(1))a$ we can replace $|S_x|$ by $\rho_i a$ at cost $o(q)$ in the bound. Finally $\sum_{x\in X_i}r_x^2\ge R_i^2/|X_i|$ and $a|X_i|=(1/2+o(1))q$. This proves (4). $\square$

## 6. Completing the cover estimate

Write $u=\rho_1-1/2$. Then $\rho_2=1/2-u$ and the matching contribution in (2) is $q/4+qu^2$. Combining (2), (3) and (4), and using $\sum_i2\rho_i R_i\le2R$ in the term multiplied by $24/C$, gives

$$
\begin{aligned}
\tau &\ge \tfrac12\binom t2+3q/4+4P+11P/4\\
&\quad+qu^2-2u(R_1-R_2)+2(R_1^2+R_2^2)/q-48R/C\\
&\quad-O(\epsilon q)-o(q).
\end{aligned}
$$

The quadratic terms on the second line equal

$$
q\big(u-(R_1-R_2)/q\big)^2+R^2/q.
$$

In particular $R^2/q-48R/C\ge-576q/C^2$. This is why it suffices to control the local counts with absolute errors of order $\epsilon ka$ for $\epsilon=C^{-3}$. We conclude that the cost in the underlying graph is at least

$$
\tfrac12\binom t2+3q/4+27P/4-O(q/C^2)-o(q).
\tag{5}
$$

## 7. Exact packing and final graph

Make the deletions of Lemma 2(5). Each lost edge can lower the cover number by at most one, so (5) holds in the final graph $G$. There are $p=P-o(q)$ remaining blocks. Every exterior triangle is all blue since no red edge has a common neighbor in $X$. Within $V$ the only contacts are the four faces of each remaining block. Thus $K$ is precisely the claimed disjoint union. The number of blue edges is

$$
|B|=\binom t2+3q/2+12P+o(q)
$$

because the links and matching edges contribute $q+q/2+o(q)$ and each block contributes four blue edges and eight auxiliary ones. Therefore

$$
2\tau(G)\ge |B|+3p/2-O(q/C^2)-o(q).
$$

The reverse upper bound without the error follows by an independent cut, paying all same-side blue edges and completing the block costs as in [Section 1 of the clique construction](reservoir.md#1-statement-and-purpose). Let $C$ tend to infinity, each time choosing $s$ as in Lemma 2 and then $h$ sufficiently large that all $o(q)$ errors are at most $q/C^2$ in absolute value. Since $p\sim q/C$, the resulting error is $o(p)$.

Finally the pairing triangles and auxiliary triangles are edge-disjoint after the deletions, and cover every blue edge outside the clique. The clique itself decomposes into triangles since $t$ is a power of three. Identify $X$ with a vector space over the three-element field and use all affine lines. Each pair lies on exactly one such line. This gives a packing of size $|B|/3$ with support $B$.

By the weights in Section 2 each packed triangle has weight one, and each unpacked red edge has weight zero. Hence the total weight is $|B|/3$. Every triangle of $G$ has weight at least one. This holds for all triangles inside $V$ by Lemma 2(5) and the block and auxiliary definitions. A triangle meeting both $V$ and $X$ uses two links, and each clique triangle has weight one. Thus any packing has at most $|B|/3$ members. Even for nonnegative fractional packing weights with sum at most one per edge, summing the edge weights against the load on each edge gives the same upper bound. This establishes exact maximal cardinality. Since $q=o(t^2)$ the stated ratio follows. $\square$

## 8. Every optimum has the same support

**Corollary 5.** Every maximum triangle packing in each constructed graph uses exactly $B$. More generally every optimal fractional packing gives every blue edge load one and every red edge load zero.

**Proof.** The two auxiliary edge weights on each auxiliary triangle can be interchanged without affecting any inequality. Average these choices so both auxiliary edges have weight $1/4$. Write $w_e$ for the resulting edge weights and $z_T$ for the nonnegative values in an optimal fractional packing. Its edge loads $l_e=\sum_{T\ni e}z_T$ are at most one. By Section 7 there is equality throughout

$$
|B|/3=\sum_T z_T\le\sum_T z_T\sum_{e\in T}w_e
=\sum_e w_e l_e\le\sum_e w_e=|B|/3.
$$

Every positive-weight edge therefore has load one, and every triangle of weight greater than one has packing value zero. Each auxiliary edge belongs to exactly one triangle inside $V$. All other triangles through it use two links and have weight $5/4$. Hence each auxiliary triangle has packing value one.

These triangles saturate all blue block edges, excluding every contact from the packing. The red edges can occur only in contacts, so they have load zero. Total edge load is $3\sum_T z_T=|B|$. Each of the $|B|$ remaining edges must have load one, including those with weight zero. Taking an integral optimum gives the stated support. $\square$

The averaging argument and this stronger consequence were suggested in the [independent agent-assisted review](exact-graph-review.md#packing-and-fractional-certificate). The support is unique. The decomposition of its edges into triangles need not be unique.

## 9. Checks

The [reproduction instructions and scope](exact-checks.md) cover the finite pairing calculations, the quadratic estimate and illustrative packing certificates. The asymptotic result uses the written proofs.
