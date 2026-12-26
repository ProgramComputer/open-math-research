# Every vertex off the center retains a triangle

Proposed continuation of the [endpoint test](no-classified-endpoint.md), 26 December 2026. Write $W$ for a smallest exceptional graph, $h=\nu(W)$ and $L_a=W[N_W(a)]$ for the link at $a$. We omit isolated vertices.

An equality in the endpoint test consists of a nonempty matching $M$ in $L_v$, with $X=V(M)$ and $m=|M|$, and a cover $C$ of size $m$ of all edges of $L_v-M$ touching $X$. Put

$$
B=W-M-\lbrace vx:x\in X\rbrace .
$$

We know that $B$ is near-tight with $\nu(B)=h-m$. Its triangle support is the union of all triangles of $B$.

**Theorem 1.** For any such equality every vertex of $W$ other than $v$ belongs to the triangle support of $B$.

We first use **a different equality**, based at a vertex whose link is a book. The remainder of that test is small enough to force a contradiction. This will allow us to exclude vertices outside the support of an arbitrary equality.

## 1. A book cannot be the full link

AI Math Experiments previously reported this exclusion for their minimum core in [Appendix B, BP066–BP068](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/manuscript.md#L8756-L9062). See the [comparison of hypotheses](core-comparison.md). We give another derivation using the endpoint test and exposure bounds.

**Lemma 2.** No vertex $z$ has link consisting of an edge $yw$ and a set $T$ of independent vertices each joined to both ends of that edge.

**Proof.** Assume such a vertex exists. Use the [minimum degree five](small-components.md), [triangle deficit](triangle-deficit.md) and [five-clique exposure](five-exposure.md) results. In particular each edge is on at least two triangles, and the edges of a four-clique or five-clique with no triangles beyond the clique form a matching.

We have $|T|\ge3$. Take distinct $i,j\in T$ and the matching $yi,wj$ at $z$. Its remaining link edges are covered by $y,w$, so

$$
B'=W-\lbrace zy,zw,zi,zj,yi,wj\rbrace
$$

is near-tight by [the endpoint theorem](no-classified-endpoint.md). No triangle of $B'$ contains $z$.

No triangle component of $B'$ is an isolated unit $U$, meaning a four-clique or five-clique. In fact $U$ contains at most one member of $T$. Any new exposure of an edge of $U$ either comes from $z$ or uses $yi$ or $wj$ away from $z$. Each of these matching edges gives at most one such exposure. For example, if $y\in U$ then $i\notin U$, and $i$ sees at most one member of $U$ in $B'$, since two neighbors there would place it in the component. When $U$ misses at least one of $y,w$, the vertex $z$ contributes at most one exposure, giving at most three in total. When $U$ contains both $y,w$, its vertices exclude $i,j$. Here $i$ already sees $w$ in $B'$ and $j$ sees $y$, so the only possible exposure from the matching is $yw$, also counted from $z$. Again there are at most three exposures. Both bounds contradict the matching condition on unexposed edges.

Thus the triangle support $P$ of $B'$ consists of just its unclassified component. Write

$$
O=V(W)\setminus(\lbrace z,y,w\rbrace\cup T).
$$

Every edge incident to $O$ remains in $P$, since it loses at most one triangle to the matching and none through $z$. In particular every member of $O$ has degree at least five in $P$, and $|O|\ge2$ since every member of $T$ has at least two neighbors in $O$. For any $t\in T\setminus\lbrace i,j\rbrace$ the triangle $ywt$ survives. Thus $yw$ belongs to $P$ and each such $t$ has degree at least four in $P$.

Suppose first that $B'$ has no unavoidable edge. By minimality of $W$ and [the shape list](bipartite-core.md) in Lemma 5 there, $P$ is a five-wheel, a five-clique missing an edge, or a central four-clique or five-clique with attached units sharing one edge each with the center. The first two shapes have at most one vertex of degree at least five. In the last shape each attached unit has at least two private vertices, those off its shared edge. They have degree at most four in $P$. They therefore lie in $\lbrace y,w\rbrace\cup T$, so at least one is $y$ or $w$. If two units are attached, $y,w$ must be private to different units. This contradicts $yw\in E(P)$. For a single attachment the central clique also has at least two private vertices, with the same contradiction.

Suppose instead that $g$ is unavoidable. Then $B'-g$ is classified by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). As in [Section 2 of the triangle-free remainder proof](residual-endpoint.md), $P$ is formed from the triangles on $g$ with units attached along their sides. Each unit has just one side in such triangles, and vertices of the unit off this side are private in $P$. Without units only the two ends of $g$ could have degree at least three. This is impossible since $O$ and any $t\in T\setminus\lbrace i,j\rbrace$ give at least three such vertices.

For any unit $U$, its at least two private vertices must include $y$ or $w$ by the degree argument above. Thus $U$ contains both, since $yw\in E(P)$. This excludes $i,j$ from $U$, and any private member of $T$ then has degree at least four in $P$. Consequently $y,w$ must both be private. Indeed in a four-clique there is no private member of $T$, and in a five-clique there are three private vertices with at most one in $T$. No second unit is possible. All of $O$ except possibly the endpoint of $g$ outside $U$ must lie in $U$, since the other vertices of $P$ have degree two. In particular $i$ has a neighbor $o\in O\cap U$. Then $iwo$ is a triangle in $B'$, contradicting privacy of $w$. This proves the lemma. $\square$

## 2. An arbitrary endpoint equality

Let $z\ne v$ lie outside the support of $B$. Every edge with an endpoint outside $N_W(v)\cup\lbrace v\rbrace$ retains a triangle, by the same multiplicity argument as for $O$. Thus $z\in N_W(v)$ and all its neighbors except $v$ also belong to $N_W(v)$. The link $L_z$ is a cone with center $v$.

If $z$ is unmatched, every edge of $L_z-v$ is in $M$, since the corresponding triangle through $z$ has disappeared. This is a perfect matching by the multiplicity bound on edges through $z$. It has size at least two and its removal leaves a star, contradicting the [weak endpoint bound](weak-endpoint.md) at $z$.

Otherwise let $zw\in M$. The edges in $L_z-\lbrace v,w\rbrace$ form a matching $I\subseteq M$. If $I$ is nonempty, remove $I$ and $vw$ in $L_z$. The remaining link is bipartite with a cover $\lbrace v,w\rbrace$, violating [strictness for a triangle-free remainder](residual-endpoint.md) since $|I|+1\ge2$ and $L_z$ is connected. Thus $I$ is empty. By multiplicity every remaining neighbor of $z$ sees $w$ as well as $v$, which is impossible by Lemma 2. This proves Theorem 1. $\square$
