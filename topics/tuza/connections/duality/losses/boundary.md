# Exact limit of a local induction for triangle packing and covering

Research note, 24 December 2026. The [review](review.md) covers the selector construction used in the [simultaneous theorem](joint.md). No formal verification or priority claim.

Write $\nu(G)$ for the maximum number of pairwise edge-disjoint triangles of a finite simple graph $G$. Write $\tau(G)$ for the fewest edges meeting all its triangles. [Tuza’s conjecture](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le2\nu(G)$ for every $G$.

## A terminal set with arbitrary neighborhoods

Suppose we know the entire graph on a terminal set $U$ and a boundary set $B$ disjoint from it. Let $L$ be the edges on $B$ and $C$ the remaining edges, each of which meets $U$. An ambient graph $G$ extends $C\cup L$ by adding vertices with **no neighbors in** $U$. The exterior $J=G-U$ may otherwise be arbitrary, with $J[B]=L$. We assume $U$ is nonempty.

Choose a packing $P$ in $C\cup L$. Put $S(P)=E(P)\cap L$, the set of boundary edges used by $P$. A packing in $J-S(P)$ can be combined with $P$. Therefore induction on Tuza’s conjecture works at this particular terminal set if

$$
\tau(G)\le\max_P\bigl(2|P|+\tau(J-S(P))\bigr).
$$

Let $D(G,U)$ be the left side minus the right side. The test allows the packing to depend on the entire graph and permits an arbitrary optimal cover of each residual graph. Even triangles of $L$ can be packed. The following criterion identifies exactly what can be guaranteed on the basis of the prescribed local graph.

**Theorem.** The largest possible signed deficit over all ambient graphs realizing the prescribed data equals

$$
\max_G D(G,U)=
\min_P\left(
|S(P)|-2|P|+
\max_{K\subseteq L-S(P),\ K\text{ triangle-free}}\tau(C\cup K)
\right).
$$

Here $K$ ranges over spanning edge subgraphs. In particular, nonpositivity on the right is necessary and sufficient for this induction to work at $U$ in **every** ambient graph. A positive value only obstructs this proof technique. The test ignores the slack $2\nu(J-S(P))-\tau(J-S(P))$ and cannot exclude an induction at a different terminal set.

**Upper bound.** For any $P$, let $W$ be a minimum cover of $J-S(P)$. Buy $W$ and $S(P)$. The remaining boundary graph $K=L-(S(P)\cup W)$ is triangle-free. Any surviving triangle meets $U$ and lies in $C\cup K$. Buying a cover of this last graph completes the cover for at most the stated budget. Minimize over $P$.

## A realization lemma for optimal cover costs

For $X\subseteq L$, call $X$ legal when $L-X$ is triangle-free. Assume $f$ is integer-valued on the legal sets and, whenever $X$ is legal and $e\in L-X$,

$$
f(X)\le f(X\cup\lbrace e\rbrace )\le f(X)+1.
$$

There is a graph $J$ with $J[B]=L$ and an integer $A$ such that for every legal $X$ the minimum size of a triangle cover $W$ of $J$ with **exactly** $W\cap L=X$ equals $A+f(X)$. No cover has an illegal trace. Conversely, for any $J$ the minimum cost of a cover **containing** $X$ is integer, nondecreasing and increases by at most one upon adding a boundary edge. Our construction makes the two costs equal on every legal $X$.

**Construction.** Add one vertex $z$. For each edge $e=ab$ in $L$ choose an order of its endpoints. Add four fresh vertices $p_e,q_e,r_e,y_e$ and all edges at distance one or two in the sequence

$$
a,b,p_e,q_e,r_e,z,y_e.
$$

Let $h$ exceed the maximum value of $f$. Make an auxiliary graph on the vertices $y_e$ and new sets $R_Y$ indexed by the legal sets $Y$. Take $|R_Y|=h-f(Y)$, so each set is nonempty. Join every pair of distinct sets $R_Y,R_{Y'}$ completely. Join each vertex of $R_Y$ to $y_e$ whenever $e\notin Y$. These are all auxiliary edges. Replace each such edge by a path of length three with fresh internal vertices, and join $z$ to every vertex of the resulting subdivision. This completes $J$. In particular, do not add an unsubdivided auxiliary edge.

The triangles of $J$ are exactly those in $L$, the consecutive triples in each sequence, and the cones from $z$ to edges of the subdivided auxiliary graph. Indeed the subdivision is triangle-free. New auxiliary vertices have no neighbors outside it except $z$. The two neighborhoods of the sequences and the subdivision intersect only on the spokes $zy_e$ and the center $z$. Private sequence vertices from different sequences are nonadjacent. A triangle using one such vertex and two boundary vertices must use that sequence’s edge $ab$. The square of a path has only consecutive triples as triangles. No vertex of $B$ is adjacent to $z$.

**Cost.** For each sequence, its six consecutive edges act as the vertices of a path with five edge constraints. A paid diagonal can instead satisfy an individual constraint, since it belongs to just one triangle. Fix the status of the first edge $e$ and last edge $zy_e$. The minimum additional cost is two when at least one endpoint is paid and three otherwise. The uncovered part of the path has a matching of the stated size, giving a lower bound even if private diagonals can be used. Alternating internal vertices attain the bound, with one private diagonal if needed. For each subdivided auxiliary edge the analogous cost on its four consecutive spokes is one if either endpoint spoke is bought and two otherwise. The extra costs use disjoint edge sets, so they add.

Fix a legal trace $X$ and let $Y_0=\lbrace e:zy_e\text{ is bought}\rbrace$. Write $b=|L|$, let $p$ be the number of auxiliary edges before subdivision and let $r=\sum_Y |R_Y|$. Let $T$ be the members of the sets $R_Y$ whose spokes to $z$ are not bought. After the internal choices above, the total cost equals

$$
3b+p+r+|X\cap Y_0|-|T|+j,
$$

where $j$ is the number of auxiliary edges with both endpoint spokes unbought. Indeed the two endpoint purchases of each five-constraint path together with its internal cost give three plus one exactly when both endpoints are bought. A three-constraint path contributes its internal cost and has its endpoint purchases counted separately.

Every violation counted by $j$ has an endpoint in $T$. Buying the spoke at one such endpoint increases the number of purchases by one and lowers $j$ by at least one. Repeat until $j=0$. The resulting cost is no higher. Now all of $T$ lies in at most one class $R_Y$. For nonempty $T\subseteq R_Y$ we must have $L\setminus Y\subseteq Y_0$. Choosing $T=R_Y$ and $Y_0=L\setminus Y$ is optimal for that class. Thus the minimum cost with $T$ nonempty is

$$
3b+p+r-h+\min_{Y\text{ legal}}(f(Y)+|X\setminus Y|)=3b+p+r-h+f(X).
$$

The last equality follows by applying the one-edge inequality along $Y\subseteq X\cup Y$, then using monotonicity at $X$. The choice $Y=X$ attains equality. The case $T=\varnothing$ costs at least $3b+p+r$ and cannot be better. This proves the lemma with $A=3b+p+r-h$.

## Sharpness

Apply the lemma to $f(X)=-\tau(C\cup(L-X))$. This function has the required increments because deleting an edge cannot increase the covering number and decreases it by at most one. Use the constructed $J$ as the exterior and add the prescribed terminal edges $C$.

Any cover of $G$ restricts to a cover of $J$ of some legal trace $X$. Its remaining edges in $C$ must hit all triangles in $C\cup(L-X)$, so the total size is at least $A$. Conversely take a minimum cover of $J$ with trace $X=L$. Add a minimum cover of $C$. The size is $A$ and all triangles are hit. Thus $\tau(G)=A$.

For any $S\subseteq L$, buying $S$ is equivalent to deleting $S$ and counting the purchases separately. Hence

$$
\begin{aligned}
\tau(J-S)+|S|
&=A+\min_{X\supseteq S,\ X\text{ legal}}f(X)\\
&=A-\max_{K\subseteq L-S,\ K\text{ triangle-free}} \tau(C\cup K).
\end{aligned}
$$

This construction attains the claimed bound simultaneously for every $P$, proving the theorem.

## The exact one-vertex criterion

Let $U=\lbrace u\rbrace$ and $B=N(u)$. Write $c(F)$ for the ordinary vertex cover number and

$$
b(F)=\max\lbrace c(K):K\subseteq F,\ K\text{ triangle-free}\rbrace .
$$

For triangle-free $K$, the cover number of the cone over $K$ is $c(K)$. One may replace any paid rim edge by the spoke to either endpoint. Then the formula becomes

$$
\max_G D(G,\lbrace u\rbrace )=\min_{M\text{ matching in }L}(b(L-M)-|M|).
$$

Indeed the packed triangles at $u$ correspond to a matching $M$. Any additional packed rim triangle raises the term $|S(P)|-2|P|$ by one. Removing its three edges can lower $b$ by at most one, since a triangle-free graph contains at most two of the triangle’s edges and those can be covered at one vertex. Therefore additional rim triangles cannot improve the minimum.

If $L$ itself is triangle-free then $b(L-M)=c(L-M)$, and the criterion becomes the weak König–Egerváry condition of Puleo. In general $b$ can be smaller. For $K_6$ every triangle-free spanning subgraph has an independent triple. Indeed a vertex of degree at least three has an independent neighborhood and graphs of maximum degree two on six vertices without triangles also have an independent triple by inspection of their path and cycle components. Hence a perfect matching works. In contrast $K_6-M$ has independence number at most two for every matching $M$, so the ordinary weak König–Egerváry test fails. This local example is not a claim that Tuza’s inequality for such links was previously unknown.

For a positive obstruction take $L$ to be the independent blow-up of $C_5$ by two. Every matching $M$ has $c(L-M)=6$. Indeed an independent set of $L-M$ induces maximum degree at most one in $L$. If it takes two vertices from a part, both neighboring parts are empty, and the two remaining consecutive parts supply at most two vertices in total. Otherwise it cannot take one from each of the five parts. Two nonconsecutive parts do supply four independent vertices. One edge per consecutive pair of parts gives a perfect matching when the two incident edges at each part use its different vertices. Thus the maximum deficit is one. Taking $t$ disjoint copies in a single neighborhood gives deficit $t$.

A smaller explicit obstruction of this type is any triangle-free non-weak-König–Egerváry link. The size of the construction is immaterial for the theorem. All added vertices remain outside the prescribed terminal neighborhoods. The construction is unrestricted in the degrees and edge codegrees of the exterior. It gives no corresponding extremal result under bounds on either parameter or under minimal-counterexample assumptions.
