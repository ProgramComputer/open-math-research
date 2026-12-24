# Mixed covers of marked triangles with overlapping exceptional components

Reviewed partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 24 December 2026. ProgramComputer with Codex assistance. [Independent blind agent-assisted review](report.md). No novelty claim. Lean or Rocq coverage ⬜ None.

## Scope and inputs

Let $F$ be a finite simple triangle-free graph with a proper edge coloring. For a set of colors $X$, let $F-X$ delete the edges of these colors. Write $c$ for the minimum vertex cover size and $\rho$ for maximum rainbow matching size. We seek

$$
\min_X (|X|+c(F-X))\le 2\rho(F).
$$

[Vamshi Jandhyala, Hexagon 2612.03499v1, §4.1, equation (3)](https://hexagonmath.org/pdf/2612.03499v1#page=8) gives the reduction from [Tuza's conjecture](https://doi.org/10.1007/BF01787705) for a graph with a set of marked edges meeting every triangle exactly once. The two unmarked edges of each triangle give the endpoints in $F$, the marked edge its color. Two edges determine at most one triangle, so this is simple and proper. Three pairwise incident unmarked edges would form an unmarked triangle or a star, and three adjacencies in that star require a triangle of marked edges. Both are impossible. Disjoint rainbow edges encode exactly edge-disjoint triangles. Buying colors and then vertices encodes exactly a triangle edge cover. This argument also applies to arbitrary properly colored triangle-free $F$ under the hypotheses below. No assumption about a fractional optimum is needed.

Use Jandhyala's definition of an ordinary graph, which excludes connected subgraphs of minimum degree at least three whose vertex cover number is odd and falls on deleting any edge. Let $Z$ be the graph on residues modulo 13 with differences $\pm1,\pm5$. Assume each component of $F$ is ordinary or a copy of $Z$ whose 26 edges have distinct colors within the copy. Call the latter copies exceptional. Distinctness is automatic for the neighborhood layers of an independent triangle transversal.

The following facts use the matching complex, whose faces are matchings. An index $b$ certifies vanishing reduced homology over $\mathbb F_2$ in dimensions $-1$ through $b-2$. Use [Jandhyala, Lemmas 4.1, 4.2 and 4.3, pp. 8–10](https://hexagonmath.org/pdf/2612.03499v1#page=8).

* Indices add under disjoint union of graphs, by the tensor product of augmented chains with degrees shifted by one.
* For an ordinary graph use $b=\lceil c/2\rceil$. This applies to every proper subgraph of $Z$ since [Proposition 4.7, pp. 11–12](https://hexagonmath.org/pdf/2612.03499v1#page=11) requires any triangle-free obstruction of order at most 13 to have exactly 13 vertices and all degrees four.
* For the full $Z$ use $b=4$. Its cover number is nine, via $\alpha(Z)=4$ as in the same source. This also follows by checking the 5-subsets and the independent set $\lbrace 0,2,4,6\rbrace$. Delete one edge $uv$ to get an ordinary graph of cover number at least eight. Add it back over the link given by deleting $u,v$, an ordinary graph of cover number at least seven. Lemma 4.1(i) gives the stated index. Every edge deletion lowers the cover number to eight. For example, deleting $01$ leaves $\lbrace 0,1,3,7,10\rbrace$ independent, and the affine automorphisms are edge-transitive.
* For any residual graph with color set $C$ and component indices $b_Q(X)$ after deleting colors $X$, Lemma 4.3 gives a rainbow matching of size at least $\min_{X\subseteq C}(|X|+\sum_Q b_Q(X))$. Our bounds vanish when every color is deleted. The residual graph need not retain all its original colors.

## A sufficient condition with three choices of components

Choose pairwise disjoint subfamilies $L,B,D$ of exceptional copies. Some exceptional copies can remain outside all three.

1. For each $Q\in L$ choose a five-edge matching $R_Q$ such that the three vertices outside the matching induce a two-edge path $H_Q$ and $c(Q-R_Q)\le7$. Here and below subtraction of a matching deletes its actual edges.
2. For $Q\in B$ choose a six-edge matching $R_Q$.
3. All the colors on all $R_Q$ and all $H_Q$ together must be distinct. Write $P$ for the colors on the matchings only. For each $Q\in B$, require $c(Q-P)\le 6$.
4. For each $Q\in D$, assign nonnegative weights to its edges, with sum at each vertex at most one. Put $C_D$ equal to all colors in these copies. For every color in $C_D$, the sum of its weights over these copies must be at least one.
5. Each remaining exceptional copy must meet $P\cup C_D$ in at least one color. Ordinary components may overlap arbitrarily with all colors.

**Theorem.** These five conditions imply the mixed inequality.

Reserve the matchings in $L,B$. They have disjoint endpoints and distinct colors. For $X$ outside $P$, remove all colors in $P\cup X$ and all reserved endpoints, and let $K_Q$ be what remains of each original component. Use the indices above on $K_Q$. In $L$, $K_Q$ is just the remaining path edges, and in $B$ it has no edges. By Lemma 4.3 the packing number is at least

$$
|P|+\min_{X\cap P=\varnothing}\left(|X|+\sum_Q b(K_Q)\right).
$$

Use any minimizing $X$. Buy $P\cup X\cup C_D$. For the cost of $C_D\setminus(P\cup X)$, each such color still has total weight at least one among the $K_Q$ for $Q\in D$. In a proper subgraph $K_Q$, the weight is at most $c(K_Q)$ by summing capacities at vertices of a minimum cover. In the full $Z$ it is at most $13/2\le 2b(Z)$ by summing all vertex capacities. Thus the extra colors cost at most $2\sum_{Q\in D}b(K_Q)$ and cover those components completely.

An ordinary component or an unchosen exceptional copy needs at most $2b(K_Q)$ vertices after buying the colors. If $K_Q=Z$ for an unchosen copy, use condition 5. A color in $C_D$ removes an edge, bringing its cover number to at most eight.

In $B$, spend six vertices per copy, charged to its six reserved edges. In $L$, spend seven vertices per copy, charging five to its reservations. If the residual path has an edge then $b(K_Q)\ge1$, paying the remaining two. Otherwise both path colors lie in $X$ by condition 3. Charge them to $X$. Such charges are disjoint. The total cover cost is at most

$$
2|P|+2|X|+2\sum_Q b(K_Q)\le 2\rho(F).
$$

A useful feature of $D$ is that its colors are bought for the cover only. They can still participate in the residual rainbow matching. For instance a subfamily in which each color occurs at least four times admits weights $1/4$. More generally the weights can vary by occurrence.

## Five reservations from any incident private pair

For **any** path of length two in $Z$, there is an $R_Q$ as in condition 1 leaving that path. Translate its middle vertex to zero, scale by the inverse of one of its two neighbors, and exchange the neighbors if necessary. Multiplications by $\pm1,\pm5$ preserve the graph, and $5^{-1}=8$ modulo 13. Thus only two cases occur.

| Path | Matching | Cover after deleting matching |
|---|---|---|
| $1,0,12$ | $(2,3),(4,5),(6,11),(7,8),(9,10)$ | $0,2,3,6,9,10,12$ |
| $1,0,5$ | $(2,10),(3,4),(6,7),(8,9),(11,12)$ | $0,1,3,4,6,7,10$ |

The displayed covers meet every edge outside the respective matching. This gives an elementary consequence without any finite computation beyond the table.

**Corollary.** Call a color private if no other active exceptional copy contains it. Suppose every nonempty subfamily of exceptional copies has a copy with two incident colors private to that copy in the subfamily. Then the mixed inequality holds. In particular one may replace the bound of nine shared colors in the earlier local argument by **nineteen**, and allow even 24 if the private pair is incident.

Indeed, while copies remain active, choose one with a private path, reserve the corresponding matching, and retire it and every copy containing one of its reserved colors. Later copies meet neither the path nor the matching. Conditions 1–5 hold with $B,D$ empty. With at most nineteen shared colors there are at least seven private edges, and a matching in $Z$ has size at most six.

The same step works when the path colors appear elsewhere, provided every other active copy containing one of them also contains some color of this five-edge matching. The other two choices in the theorem can also be interleaved. Retire a group satisfying condition 4 with all copies touched by its colors, or a group satisfying condition 2 whose disjoint reserved colors already give the required covers in that group, with all copies touched by its reservations. No later reservations or paths then clash with these choices.

For an example take an odd cycle of $m\ge5$ copies of $Z$. Use the induced 6-cycles on $0,\ldots,5$ and $6,\ldots,11$ as disjoint interfaces in each copy. Identify the second interface with the first of the next copy by translation. Every base vertex occurs in one or two consecutive copies. In a putative triangle those occurrence sets pairwise intersect and therefore share a copy. Each copy is induced since its overlaps are induced, so the base is triangle-free. Add one independent hub for each copy adjacent to all vertices of the copy. The exceptional layers each have twelve shared colors, and the four edges at vertex 12 are private. Their projections have matching number $\lfloor m/2\rfloor$ and transversal number $\lceil m/2\rceil$. Thus [Jandhyala's Theorem 4.8](https://hexagonmath.org/pdf/2612.03499v1#page=12) loses one here, and the earlier nine-color condition fails. This compares methods. [Theorem 1.1 of the same paper](https://hexagonmath.org/pdf/2612.03499v1#page=2) already covers this particular graph since every base vertex sees at most two hubs.

## Mutual reservations in two layers

Suppose two exceptional layers can be labeled as $Z$ so all their common colors are on corresponding edges. Form a graph on the 26 edges of $Z$ from the affine images of the pairs $\lbrace (0,1),(3,11)\rbrace$ and $\lbrace (0,1),(6,7)\rbrace$. If two common colors form such a pair, use both copies in $B$. A first matching for both cases is

$$
(0,5),(1,9),(2,10),(3,11),(4,12),(6,7).
$$

Together with the extra color $(0,1)$ this leaves a cover $2,4,6,8,10,12$. The second matching is given below according to the other common color. The matchings are disjoint as edge sets. Each buys the extra color required by the other.

| Common edge | Second matching | Cover of second layer |
|---|---|---|
| $(3,11)$ | $(0,1),(2,7),(3,4),(5,6),(8,9),(10,11)$ | $2,5,6,8,9,12$ |
| $(6,7)$ | $(0,1),(2,7),(3,8),(4,9),(5,10),(6,11)$ | $1,3,5,8,10,12$ |

The graph of affine images has 39 edges and independence number ten. Thus aligned layers with at least eleven common colors always permit this step. The independence calculation is an optional finite corollary. The templates above suffice whenever the indicated pair occurs.

## Checks and limit

Use Python 3.10 or later with assertions enabled. Run the following command in this folder.

~~~sh
python3 verify.py
~~~

The [checker](verify.py) tests both path templates and their orbits, the two mutual reservations and their cover lists, then branches on keeping or deleting a vertex to compute the independence number. Expected output follows.

~~~text
protected paths 78
mutual pairs 39 independence number 10
~~~

A fixed strategy using only the five-edge reservations with disjoint path colors cannot handle every abstract family. Take one copy per 26-subset of an 86-color palette, colored bijectively by its subset. To meet all copies the reserved colors must leave at most 25 colors unused. If $m$ copies are chosen this requires $5m\ge61$, yet $2m\le25$ from the protected colors. This is a contradiction. It obstructs only this particular strategy. The family itself admits the dense weights above. Its graph realization is not asserted.

The remaining question is how to treat families where no combination of these steps is known to work, and arbitrary larger obstructions. This note gives no proof of the unrestricted inequality. Its starting points are Jandhyala's §4 and the local nine-overlap argument in the [preceding argument](../README.md). Initial web searches on 24 December 2026 included ‘Tuza Jandhyala exceptional triangles ordinary hexagon 2612’ and ‘bipartite hypergraph r=3 matching covering conjecture Aharoni triangle-free rainbow graph 2nu vertex cover’. No priority claim follows.

## Removing a dense subfamily before applying the criterion

There is another way to handle dense overlaps, using a random matching rather than fractional vertex weights. In any subfamily $A$ of the exceptional copies let $C_A$ be its palette and let $d_a$ be the number of its copies using color $a$. Require only

$$
\sum_{a\in C_A}\left(1-(10/13)^{d_a}\right)\ge |C_A|/2.
$$

In particular, this holds if each color occurs in at least three of these copies, since $2\cdot 10^3\lt 13^3$.

Fix a six-edge matching of $Z$, for instance the consecutive pairs starting with $01$ and ending with $(10,11)$. In each copy independently take its image under a uniformly random affine automorphism $x\mapsto sx+t$, with $s\in\lbrace 1,5,8,12\rbrace$ and $t\in\mathbb Z_{13}$. This group is edge-transitive, so each edge is present with probability $6/26=3/13$. Distinctness inside each copy and independence between copies give the displayed sum as the expected number of distinct colors selected. Keeping one edge per selected color gives a rainbow matching of at least half the palette for some choice.

Buy $C_A$, discard the copies in $A$, and delete these colors elsewhere. Every other exceptional copy hit by these colors becomes ordinary. In the remainder, any mixed cover and rainbow matching witnessing the target inequality combine with the purchases and matching in $A$. This step can be repeated. It also works after making the other selections above if $A$ consists of still-active copies whose palettes are disjoint from all earlier reserved colors and protected path colors. To see this, make all random matching choices and palette purchases first. In the remaining graph, the earlier five-edge matchings and paths are intact, and their cover bounds can only improve. If a chosen copy has become ordinary by losing edges, retain its original role in the accounting. The argument for it uses its residual path or isolated vertex and its upper cover bound. For an earlier group under condition 4, drop the deleted colors and retain the weights on all remaining colors. The proof of the covering estimate applies unchanged to proper subgraphs.

An alternative deterministic criterion is to find a subfamily $A$ and a rainbow matching using colors $P_A$ within it such that the sum of the cover numbers of the copies after deleting $P_A$ is at most $|P_A|$. Buy $P_A$ and those covers, then discard $A$ and delete the same colors elsewhere. The mutual reservations above are a special case.

Additional web searches on 24 December used ‘site:github.com Tuza Jandhyala mixed matching complex circulant 13 vertex independent transversal triangle’, ‘site:x.com Tuza Jandhyala triangles independent transversal’ and ‘Tuza triangle-free circulant rainbow Z13 independent set topological cover Jandhyala’. Indexing of GitHub and X is incomplete. [The author’s release page](https://hexagonmath.org/2612.03499v1) reports no Lean verification of the topological statements used here.
