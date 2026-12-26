# Disjoint perfect matchings in two reduced links

Structural result of the [paired link comparison](paired-links.md) on [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No claim of formal verification or priority.

## 1. A necessary condition for a first failure

We keep the definitions of the paired link comparison. A first failure of [Ruilin Shi's joint assertion](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L135-L212) satisfies $\tau(G)=2\nu(G)$ and every exact reduction has a classified remainder. This means each triangle component of such a remainder is a four-clique or a five-clique.

Take adjacent vertices $x,z$ of such a first failure $G$. Write $L$ for the graph induced by $N_G(x)\setminus\lbrace z\rbrace$, and $H$ for the graph induced by $N_G(z)\setminus\lbrace x\rbrace$. Their common vertex set is $T=N_G(x)\cap N_G(z)$. It has at least two vertices by Shi's Lemma 2.1.

**Theorem 1.** Suppose $L,H$ are both bipartite.

1. There are edge-disjoint perfect matchings $M$ of $L$ and $N$ of $H$.
2. No minimum vertex covers of $L,H$ cover $T$ between them. In particular $L\cup H$ is nonbipartite.

The union uses just the edges in the two links. Edges from $V(L)\setminus T$ to $V(H)\setminus T$ are not included.

**Corollary 2.** The union of the two reduced links at every edge of a first failure is nonbipartite. If the two links are bipartite then the common neighborhood is disconnected. If the closed neighborhoods of $x,z$ are nested, removing the smaller center from the link of the larger center must leave a nonbipartite graph.

Indeed if $G[T]$ is connected the bipartitions on $T$ agree after interchanging sides if necessary, so their union is bipartite. If the closed neighborhoods are nested the union is just the larger reduced link.

The difficulty is that separate perfect matchings might be forced to compete for edges in $G[T]$. Our proof minimizes the loss in one link when the other has taken its perfect matching. A positive loss implies that $G[T]$ is itself just a matching and that one can exchange any two of its edges assigned to different sides. This would force one link to use more than half of these edges in every perfect matching, contradicting the one-center condition.

## 2. Elementary matching facts

Write $\mu(J)$ for the matching number of a graph $J$. A vertex is exposable in $J$ if some maximum matching of $J$ misses it.

**Lemma 3.** Both $L$ and $H$ have perfect matchings. Each perfect matching has a disjoint perfect matching in the same graph.

**Proof.** Consider either graph $J$ as the link at a center after omitting the opposite center. Every maximum matching of $J$ covers $T$. Otherwise append the edge from a missed $t\in T$ to the opposite center. In the full link the opposite center together with a minimum vertex cover of $J$ covers every edge at cost equal to the enlarged matching size, by König's theorem. This contradicts [Shi's matching endpoint condition, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269).

If a maximum matching misses a vertex, start from it and take the vertices $U$ in its bipartite side reachable by alternating paths of even length, including the start. These paths begin with a nonmatching edge. All of $U$ is exposable by reversing paths. Hence $U$ misses $T$, so its full link neighborhood is unchanged by the omitted center. Every neighbor of $U$ is matched back into $U$ by the absence of augmenting paths and the definition of reachability. There is at least one such neighbor since each edge of $G$ lies on a triangle. Take just those matching edges. Their number equals the size of the neighborhood of $U$, which covers every full link edge touching their endpoints. This again violates Shi's condition.

Finally if removing a perfect matching lowers the matching number, a minimum vertex cover after removal together with the opposite center covers all remaining link edges with at most as many vertices as the matching has edges, the same contradiction. $\square$

**Lemma 4.** Let $J$ be bipartite.

1. A vertex is exposable exactly when it is absent from every minimum vertex cover.
2. Relative to any fixed maximum matching, an exposable vertex may be exposed by an alternating path of even length from a missed vertex on the same side. Such paths to exposable vertices on opposite sides are disjoint. In particular the two exposures can be made simultaneously.

**Proof.** Any minimum cover must take exactly one endpoint of each member of any maximum matching and no missed vertex, by König's theorem. If $t$ is never missed then $\mu(J-t)=\mu(J)-1$, so a minimum cover of $J-t$ extended by $t$ has the right size. This proves the first part.

For the path assertion compare the fixed matching with a maximum one missing the target. If the target is already missed use a path of length zero. Otherwise its alternating component in the symmetric difference is a path with equal counts of both kinds of edges, since neither matching admits an augmenting path. To see disjointness, direct nonmatching edges from the first side to the second and matching edges in reverse. The first path follows the directions and the second follows them backwards. An intersection would give a directed walk, hence a directed path, from a missed vertex on the first side to one on the second. This is an augmenting path. $\square$

## 3. What a matching loss requires

Write $m=\mu(L)$ and choose a perfect matching $M$ of $L$ maximizing

$$
n=\mu(H-M).
$$

Put $J=H-M$. Suppose for contradiction that $n<\mu(H)$. The graph $J$ has no isolated vertex, because $H$ has two edge-disjoint perfect matchings by Lemma 3, and $M$ deletes at most one edge at each vertex.

Let $U$ be the set of vertices of $T$ exposable in $J$. This set is nonempty. An augmenting path in $H$ for a maximum matching of $J$ must traverse a deleted edge. The portion up to, but not including, the first deleted edge is an even alternating path in $J$ from a missed vertex to a vertex of $T$. Reversing this portion exposes the latter vertex.

**Lemma 5.** Each $t\in U$ has its partner in $M$ in $U$.

**Proof.** Suppose $t$ has partner $u$ outside $U$. If $u\in T$ choose a minimum vertex cover of $J$ containing $u$, possible by Lemma 4. Otherwise take any minimum vertex cover of $J$. Use it at $z$, a bipartite side of $L$ at $x$, and also pay $xz$.

Take any maximum matching $N$ of $J$ exposing $t$. Delete $x,z$ and the edges of $(M\setminus\lbrace tu\rbrace)\cup N$. Pack $M$ except $tu$ at $x$, pack $N$ at $z$, and append $xzt$. We have $m+n$ triangles. Pay the $m+n-1$ deleted matching edges, and the $m+n+1$ edges through $x,z$ specified above. These meet all lost triangles. In particular $tu$ either lies outside $H$ or is covered at $z$ by the choice of $u$. All other edges of $H$ missing from $J$ are paid separately. This gives an exact reduction.

Two distinct choices of $N$ are impossible. Their remainders differ only on edges of $H$, so the endpoints of the difference induce a bipartite subgraph of $G$. Apply Lemma 1 of the paired link comparison to a changed edge. Any triangle on it at $z$ is already covered by the vertex cover of $J$, and any at $x$ by the side of $L$. Every other edge absent from both remainders is paid separately. This contradicts the lemma.

But $N$ misses a vertex $w$ on the side opposite $t$ because the two sides of $H$ have equal size. In $J$ take any neighbor of $w$. It is matched by maximality and is different from $t$. Replacing its matching edge by its edge to $w$ gives another maximum matching still exposing $t$. This proves the lemma. $\square$

## 4. The entire common neighborhood is a matching

Fix an edge $e=uv$ of $M$ with both ends in $U$. Choose a maximum matching $N$ of $J$ exposing both $u,v$, possible by Lemma 4 since $uv$ belongs to $H$. Set

$$
K=L-N-e,
$$

where subtracting a set removes just its edges present in the graph. Then $M\setminus\lbrace e\rbrace$ is a maximum matching of $K$. Otherwise a perfect matching $M'$ there would leave $N\cup\lbrace e\rbrace$ in $H-M'$, contradicting the choice of $n$.

**Lemma 6.** Every $t\in T\setminus U$ is matched in $M$ outside $T$ and in $N$ inside $T$. Moreover both endpoints of its $N$ edge are exposable in $K$.

**Proof.** Write $M_t,N_t$ for these matching edges. Both exist since $M$ is perfect and $t$ is not exposable in $J$.

Choose a minimum vertex cover of $J$ containing $t$. Suppose either that $N_t$ is outside $L$ or that some minimum vertex cover of $K$ meets $N_t$. Use such a cover of $K$ in the latter case, and any minimum cover in the former. These two covers have sizes $n,m-1$. With $xz$ they cost $m+n$. These choices permit the two exact reductions of Theorem 2, part 1, of the paired link comparison at $t$.

To verify this, when deleting $x,z$ and $M\cup N$ we pay every matching edge, so the two smaller link covers suffice. When retaining $M_t,N_t$ we still pay all other matching edges. The retained $M_t$ is in $K$, and at $z$ either lies outside $H$ or is covered via $t$. The retained $N_t$ is in $J$ and either lies outside $L$ or is met by the chosen cover of $K$. Thus both reductions are exact, a contradiction as in Theorem 2, part 1.

Consequently $N_t$ is in $L$, and its two endpoints are exposable in $K$ by Lemma 4. If $t$ has its $M$ partner $s$ in $T$, then $s\notin U$ by Lemma 5. Applying the same argument to $s$ makes $s$ exposable in $K$ too. This is impossible since $ts$ is in $K$ and at least one of its endpoints belongs to a minimum cover there. $\square$

**Proposition 7.** The induced graph $G[T]$ is a perfect matching. Its edges inside $U$ are precisely the edges of $M$ inside $T$, and its edges outside $U$ are precisely the edges of $N$ inside $T$.

**Proof.** Any edge between two members of $U$ must be in $M$, since otherwise both endpoints of an edge in $J$ are exposable there. These edges cover $U$ by Lemma 5. Lemma 6 excludes any additional edge of $M$ inside $T$.

The ends $u,v$ of $e$ are both exposable in $K$ via $M\setminus\lbrace e\rbrace$. Thus neither is adjacent to a vertex of $T\setminus U$. Otherwise this edge, missed by $N$ since $N$ exposes $u,v$, would belong to $K$ and join two exposable vertices by Lemma 6. The choice of $e$ was arbitrary among the matching edges on $U$. Repeating the argument with the corresponding choice of $N$ for each $e$ rules out all edges between $U$ and $T\setminus U$.

Returning to the original $e,N$, every edge on $T\setminus U$ belongs to $N$, since its ends are both exposable in $K$. Lemma 6 shows these edges cover $T\setminus U$. There is no edge of $N$ on $U$, as those edges belong to $M$. This proves the proposition. $\square$

## 5. Every allocation of the same size is possible

Write $P=E(G[T])$, and $A=M\cap P$, $p=|A|>0$. Thus $N\cap P=P\setminus A$ by Proposition 7. For each $e\in A$ we can choose $N$ as above. Then $H$ has a matching $N\cup\lbrace e\rbrace$ of size $n+1$ meeting $P$ exactly in $(P\setminus A)\cup\lbrace e\rbrace$.

**Lemma 8.** If $f\in P\setminus A$, then some optimal choice of $M$ has intersection $(A\setminus\lbrace e\rbrace)\cup\lbrace f\rbrace$ with $P$.

**Proof.** Both ends of $f$ are exposable in $K$ by Lemma 6. They are on opposite sides of $L$, so Lemma 4 gives a maximum matching of $K$ exposing both. Append $f$ to make a perfect matching $M'$ of $L$. The matching $(N\setminus\lbrace f\rbrace)\cup\lbrace e\rbrace$ avoids $M'$, so $M'$ is again optimal. It uses $f$ and among other edges of $P$ uses only edges of $A\setminus\lbrace e\rbrace$.

Put $N'=(N\setminus\lbrace f\rbrace)\cup\lbrace e\rbrace$. This maximum matching of $H-M'$ exposes both ends of $f$, since $e,f$ are disjoint. Apply Proposition 7 to $M'$ with distinguished edge $f$ and matching $N'$. Every edge of $P$ omitted by $M'$ must belong to $N'$. The latter uses none of $A\setminus\lbrace e\rbrace$, so all these edges belong to $M'$. $\square$

By successive exchanges, every $p$-element subset of $P$ occurs for an optimal choice. This is immediate if $p=|P|$. Every perfect matching of $L$ uses at least $p$ edges of $P$. Otherwise extend its set of such edges to a $p$-set $A$ from an optimal choice, take $e$ in the difference and use the matching of size $n+1$ constructed at the start of this section. It avoids the given perfect matching, contradicting maximality of $n$. This uses the fact that edges in both links are precisely those of $P$.

Every perfect matching of $H$ uses more than $|P|-p$ edges of $P$. Otherwise some $p$-set of $P$ avoids it, and its optimal perfect matching of $L$ leaves a perfect matching in $H$, contrary to $n<\mu(H)$. But each link has two edge-disjoint perfect matchings by Lemma 3. Thus

$$
2p\le |P|,\qquad 2(|P|-p+1)\le |P|,
$$

a contradiction. This proves the disjoint matching conclusion of Theorem 1.

Finally, minimum vertex covers meeting all common vertices between them would give $c=s$ in Theorem 2, part 1, of the paired link comparison. The disjoint perfect matchings both saturate $T$, so this is impossible. If $L\cup H$ were bipartite we could take one bipartite side restricted to $L$ and the other side restricted to $H$. These covers are minimum by perfectness and cover $T$ between them. This proves Theorem 1. $\square$

This is a necessary condition on first failures. It leaves open the case of two bipartite links whose possible minimum covers cannot be coordinated. The general joint assertion and Tuza's unrestricted inequality remain open.
