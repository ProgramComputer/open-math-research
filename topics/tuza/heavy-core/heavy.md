# A core of edges in at least three triangles

Reviewed partial theorem on [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC. See the [independent agent-assisted review](heavy-review.md). No Lean or Rocq coverage or priority claim.

## 1. Result and method

For a finite simple graph $G$, let $\nu(G)$ be the largest number of pairwise edge-disjoint triangles. Let $\tau(G)$ be the fewest edges meeting every triangle. Call an edge **heavy** if it belongs to at least three triangles and **thin** if it belongs to exactly two. Write $H(G)$ for the spanning subgraph of heavy edges, with all counts taken in $G$.

**Theorem 1.** Suppose $G$ has no isolated vertices, $\tau(G)>2\nu(G)$ and every subgraph with fewer edges satisfies Tuza's inequality. Let $D$ consist of the vertices of degree five in $G$. Then $H(G)-D$ is nonempty and has minimum degree at least six.

**Corollary 2.** If $H(X)$ is five-degenerate, then $\tau(X)\le2\nu(X)$.

Here five-degenerate means each nonempty subgraph has a vertex of degree at most five. A counterexample $X$ would contain an edge-minimal counterexample $G$, with isolated vertices discarded. Every heavy edge of $G$ is heavy in $X$, so Theorem 1 gives the contradiction. This criterion allows arbitrarily many triangles on each heavy edge. It places no bound on the degree or degeneracy of $X$ itself.

The [six-degeneracy theorem](https://github.com/ProgramComputer/open-math-research/blob/44c5d102d96fb23cc275aa785ec4d67dc6595e65/topics/tuza/six-degenerate/paper.tex) gives minimum degree seven in $G-D$ when counting **all** edges. Here we track how many neighbors still count when thin edges are ignored. The issue is that a single vertex may have arbitrarily many thin neighbors. We group them into paths in its link and show that the paths may be represented by their endpoints and length parities. Each contributes one unit toward covering the heavy spokes. The path forest has at most five terminals in $A$, and the matching test has at most six vertices in $T$, as defined in §§4 and 5.

This use of thin edges is related to Liuning Peng's [rooted-packing note, Theorem 3](https://gist.github.com/Magicalliuning/f869b3dcec423417e1a25ca7a3330675/1bf2df1bfe0d29d3dcf78bb575e9a44777417e8c), which reports an induced-tree restriction in the triangle intersection graph. The forest below concerns paths in a **single vertex link** and includes connections across heavy spokes. The proof does not use the rooted-packing criterion or require a common reachable member in a maximum packing.

## 2. Local budget

Throughout take $G,D$ as in Theorem 1. Each edge lies in at least two triangles. An edge in none could be deleted. For one in a unique triangle, delete the triangle's three edges, add that triangle to a packing and add its other two edges to a cover.

We use the following form of the residual argument from [the six-degeneracy paper, §2](https://github.com/ProgramComputer/open-math-research/blob/44c5d102d96fb23cc275aa785ec4d67dc6595e65/topics/tuza/six-degenerate/paper.tex). Let $U$ be one or more centers. Given a packing $P$, put $S$ equal to its edges outside the centers, meaning those that have neither endpoint in $U$. Delete $U$ and $S$, then take a minimum cover of the remaining graph and let $J$ be the graph left after removing that cover. Thus $J$ is triangle-free. A packing after the first deletion can be extended by $P$. As a consequence one cannot cover all triangles in the union of $J$ and all edges incident with $U$ using at most

$$
2|P|-|S|
$$

edges. Otherwise these edges, $S$ and the minimum cover would prove Tuza's inequality in $G$.

In particular, for one vertex $u$, its link is $L=G[N_G(u)]$. A matching in $L$ supplies one packed triangle through $u$ per matching edge and hence one unit of budget per edge. The matching edges have already been paid. A vertex cover of the remaining link edges gives a cover by the corresponding spokes from $u$.

## 3. Long paths in the link

The degree in $L$ of a neighbor $x$ is the number of triangles through $ux$. Call $x$ a terminal if $ux$ is heavy. All other vertices have degree two in $L$. Consider a path with two terminal endpoints, at least one internal vertex and all internal vertices of degree two. We allow coincident ends when such a path goes around a cycle. Its length counts edges.

**Lemma 3.** On a path of length $2k$, we may use exactly one endpoint in the matching, chosen arbitrarily. On a path of length $2k+1$, we may use neither endpoint, or both if distinct. In either case we can meet the following cost rule. Pay for the spoke to each unused endpoint as part of the terminal cover. Then the matching budget minus payments for spokes to internal vertices is one.

For length $2k$, match alternating edges starting from the chosen end, for $k$ edges. The edges left are $k-1$ disjoint internal edges and one edge at the unused end. For length $2k+1$ with neither end used, match the $k$ alternating internal edges. There are $k-1$ internal edges left and one edge at each end. With both ends used the $k+1$ matching edges leave $k$ internal edges. Pay one internal spoke per internal edge left. This suffices even before using the exterior cover. For coincident ends in the even case, pay that terminal's spoke since its unused incidence requires payment.

**Lemma 4.** The edges of $L$ incident with degree-two vertices form a forest.

Suppose there is a cycle consisting of such edges. If it has no terminals, it is a whole link component. Match alternating edges around it, taking $\lfloor n/2\rfloor$ edges on $n$ vertices. The remaining cycle edges admit a vertex cover of that size, since in the odd case two of them share a vertex. Pay those spokes.

If the cycle has terminals, break it at all of them. Each resulting path has length at least two. Use the matching at the start of each even path in cyclic order and neither endpoint of each odd path, so the choices form a matching. One unit per path in Lemma 3 pays every terminal spoke.

In either case delete just the spokes to cycle vertices and all matching edges. Add the packed triangles to a packing of what remains. The matching edges and the specified spokes cover everything lost. Indeed every internal vertex on the paths has degree two, and every spoke to a terminal on the cycle was bought. The total payment is at most twice the number of packed triangles, contradicting minimality.

Consequently every nonterminal belongs to exactly one maximal such path. Contract the internal vertices of each path to represent it by a single edge. This gives a simple forest on the terminals, with no loops or parallel edges. Keep ordinary direct edges between terminals separately. The same terminal pair may carry both a direct edge and a path.

## 4. The terminals after excluding degree-five neighbors

By [Theorem 1 and §2 of the six-degeneracy paper](https://github.com/ProgramComputer/open-math-research/blob/44c5d102d96fb23cc275aa785ec4d67dc6595e65/topics/tuza/six-degenerate/paper.tex), $G-D$ is nonempty and has minimum degree at least seven. We also use the degree-five facts recorded there. The vertices of $D$ are independent, each of their links misses at most one edge, and two degree-five vertices have at most three common neighbors, with both links complete if there are three.

Assume some $u\in V(G)\setminus D$ has at most five heavy neighbors outside $D$. Denote these terminals by $A$, of size $n\le5$. List its neighbors in $D$ as $v_1,\ldots,v_d$. They too are terminals, since their links miss at most one edge.

For each $i$, put $B_i=N_G(v_i)\setminus\lbrace u\rbrace$ and $A_i=B_i\cap N_G(u)$. The four-element set $B_i$ has either a triple $A_i$ with the fourth element $p_i$ outside $N_G[u]$, or $A_i=B_i$. In the triple case $B_i$ spans a clique since $up_i$ is already the missing edge. In the four-element case $A_i$ misses at most one edge. In both cases each $x\in A_i$ is adjacent to $v_i$ and at least two other members of $A_i$. Thus $ux$ is heavy and $A_i\subseteq A$. In particular no compressed path ends at a $v_i$.

Two sets $A_i,A_j$ meet in at most two points, and if they meet in two then both are four-sets. This follows from the degree-five overlap fact by including the common neighbor $u$. Since $n\le5$, a four-set excludes every other set. Two triples are possible only on five points, in which case they have one common point. There is no room for a third triple meeting each in at most one point. Hence $d\le2$.

At least one thin neighbor is present, since $u$ has at least seven neighbors outside $D$. By Lemma 4 the compressed path forest on $A$ has $r\ge1$ edges and $2\le n\le5$.

## 5. Use at most one additional center

If $d=0$, take $U=\lbrace u\rbrace$. Otherwise take $U=\lbrace u,v_1\rbrace$. Write $s=1$ in the second case and $s=0$ in the first. Let $T$ consist of $A$ and also $v_2$ if $d=2$, with $a=|T|=n+d-s$.

Choose the path matchings of Lemma 3 without reusing endpoints. Let $W$ be the set of endpoints used by those matchings and $R$ the set of endpoints at which at least one incident path requires a spoke payment. They may overlap.

When $s=1$, pack $uv_1x$ for a choice $x\in A_1\setminus W$. Pack also $v_1yz$ for an adjacent pair in $B_1\setminus\lbrace x\rbrace$, using $p_1$ as one element in the triple case. These two triangles give three units of budget as just $yz$ lies outside $U$. In either case add triangles at $u$ for a maximum matching of the direct edges on $T\setminus W$, removing $x$ and the edge $yz$ when applicable. Let its size be $m$. All the triangles are edge-disjoint. In the triple case $yz$ contains a point outside the link, and in the four-set case it joins two terminals in $A$. Thus it cannot be an edge of a path.

The matching on the paths leaves $r$ units toward terminal spokes. The total available budget after internal payments is therefore $r+m+3s$. To estimate the number of terminal spokes needed we use $J$ from §2.

**Lemma 5.** If $s=1$, at most one forbidden pair in $T$ is needed to ensure the following. For any independent set $I$ in $J[T]$ avoiding that pair, after paying all spokes from $u$ to $T\setminus I$, at most two further spokes at $v_1$ suffice to meet every triangle through $v_1$ in the union of $J$ and the edges incident with $U$ after the initial payments.

This is [the forbidden-pair argument of the six-degeneracy paper, §5](https://github.com/ProgramComputer/open-math-research/blob/44c5d102d96fb23cc275aa785ec4d67dc6595e65/topics/tuza/six-degenerate/paper.tex). For completeness put $K=J[B_1]$. If its edges are covered by at most one vertex, buy that spoke if needed and $uv_1$. Otherwise $K$ contains two disjoint edges, since a triangle-free family of pairwise intersecting edges has a common endpoint. The independent set $I\cap B_1$ then has size at most two. Choose two vertices of $B_1$ covering $K$ and containing $I\cap B_1$, if possible, and buy their spokes. Such a choice fails exactly when no nonadjacent pair remains in $B_1\setminus I$. This forces $|I\cap B_1|=2$ and the other two vertices adjacent. Together with the two disjoint edges they form a path whose ends are $I\cap B_1$, with no other edges possible. Forbid just the pair of ends of this path if it occurs in $T$. This proves the lemma.

Set $e=a-|R|$. The triangle-free graph on the $e$ eligible vertices in $T\setminus R$ has a nonedge when $e\ge3$ and at least two nonedges when $e\ge4$. Consequently even with the possible forbidden pair an independent set $I$ can be taken of size

$$
g(e,s)=
\begin{cases}
2 & e\ge3+s,\\
1 & 1\le e<3+s,\\
0 & e=0.
\end{cases}
$$

Buy all terminal spokes to $T\setminus I$. This includes the required endpoints $R$. Direct edges remaining in $J[T]$ are covered by independence. Use Lemma 5 for $v_1$ when present. The cost is at most $a-g(e,s)+2s$ after the internal payments. Thus a contradiction follows whenever

$$
r+m+g(e,s)+s\ge a.
$$

## 6. Checking the finite choice

The [checker](heavy-check.py) enumerates all compressed path forests up to vertex permutations on $2,3,4,5$ terminals in $A$. It then considers all path parities, all labeled lists of neighbor sets from §4 up to exchanging the two triples, and all allowable direct adjacencies on $A$. Label the two triples in the enumeration order to specify $v_1$. The direct adjacencies from $v_i$ are exactly those given by $A_i$. We only require each vertex of $A$ to have degree at least three in the original link, computed as the number of incident paths plus the number of direct neighbors, counting each occurrence in a set $A_i$ once.

For each case the checker tries the path endpoint choices, then $x$ and $yz$ when needed, and computes $m$ by either leaving the least remaining vertex unmatched or pairing it with each available neighbor. In the triple case any allowed pair using $p_1$ is sufficient as it never deletes a direct edge. All 169,366 enumerated cases, counted with multiplicity, admit the inequality in §5. For instance a required four-set missing a given edge can become complete when that edge is added as an optional adjacency. This contradiction proves Theorem 1.

Use Python 3.10 or later with assertions enabled. From this directory run

~~~sh
python3 -B heavy-check.py
~~~

Expect the [recorded output](heavy-check.log), ending with zero uncovered cases and `PASS`.
