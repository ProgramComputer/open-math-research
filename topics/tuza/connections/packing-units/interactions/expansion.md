# An expansion test before paying for units

24 December 2026. Reviewed partial theorem. [Independent review](expansion-review.md). No Lean or Rocq verification. Use the [forest notation](forest/forest.md) for any maximum packing in a finite simple graph. Let $D$ be the union of the exceptional owners' edges and $R=G-D$. The type of an exceptional owner is defined by its pages with the other two edges in $R$. Owners of type 1 have no pages, owners of type 2 have pages on just one edge, and type 3 has a single tip on all three edges.

Form a simple graph $L$ on the exceptional owners. Join two owners if some triangle contains an edge of each. Make no preliminary cover payments. Here $N_L(A)$ is the union of the open neighborhoods of the members of $A$ and may meet $A$. A triangle on three owners contributes all three links. In particular $L$ can have many more edges than the [demand graph](cycle.md).

**Deletion rule.** Remove a nonempty set $S$ of type 1 or 2 owners and a set $T$ of exceptional owners disjoint from $S$, provided $|T|\le |S|$ and the following test succeeds. Choose one edge of every owner of $S$, mandatory on the page base in type 2. Every triangle using an edge of $S$ must contain a chosen edge or use an edge of $T$. In particular any independent set $S$ in $L$ with these types and at most $|S|$ neighbors works with $T=N_L(S)$.

Pay the chosen edges and all three edges of each owner in $T$. This costs at most $2(|S|+|T|)$, and hits every triangle using any removed edge. In the independent case the owners and pages are paid individually. Every other triangle through $S$ uses an edge of a neighbor. A second rule removes any type 3 owner of degree at most one in $L$. Pay an edge meeting all of its cross triangles toward its sole neighbor, available by the [local lemma](forest/forest.md#the-local-packing-obstruction), or any edge in the absence of crosses. Pay its opposite edge to the tip as well. There can be no triangle on three owners through this vertex of $L$.

In either rule, delete the three graph edges of each removed owner. The remaining packing stays maximum because it can be extended by the removed owners. Each old unit persists and no new one appears. A clique using no removed edge has unchanged packed status on all its edges. Thus $R$ and the page types of surviving exceptional owners are unchanged. Recompute the links in $L$, since loss of a third owner can destroy a link. No new link arises.

## Consequences for a first failure

Suppose $G$ violates Tuza's inequality but every graph obtained by deleting at least one edge from $G$ satisfies it. Neither rule applies. Consequently $L$ has minimum degree at least two whenever nonempty. An independent nonempty set $S$ of owners of types 1 and 2 has **strict expansion**

$$
|N_L(S)|\ge |S|+1.
$$

There is an injection from the owners of types 1 and 2 to neighboring owners. It can be chosen to contain **any one prescribed assignment** $u\mapsto v$ along an edge with $u$ of type 1 or 2.

Indeed make a bipartite graph of these sources and a right copy of all owners, using the adjacencies in $L$. For a set $A$ of sources write $I=A\setminus N_L(A)$. These are the isolated vertices of $L[A]$. If $I$ is nonempty its neighbors lie outside $A$ and supply at least $|I|+1$ vertices besides $A\setminus I$. Otherwise $N_L(A)$ already contains $A$. This proves Hall's condition. Equality is possible only when $N_L(A)=A$, hence $A$ is a union of components of $L$. To prescribe $u\mapsto v$, delete source $u$ and target $v$. Every previously tight set of remaining sources misses $v$, since it omits its neighbor $u$. All other sets have one unit of slack. Apply Hall again.

If every exceptional owner has type 1 or 2, each component therefore has a permutation sending every vertex to a neighbor. Each edge occurs in at least one such permutation. Moreover no component is bipartite since its larger side violates strict expansion. This is a restriction on possible counterexamples, not a construction of a new triangle packing.

## Termination with a bounded part of the graph

**Theorem.** Suppose that after some sequence of the two rules, possibly empty, all components of $L$ with more edges than vertices together contain at most four owners. Then $\tau(G)\le 2\nu(G)$.

Take the union of the exceptional owners in these components, and add their edges back to $R$. This is an edge restriction of the original graph, so the restricted packing is maximum with the same units by the extension argument. Apply the [four-owner theorem](four/four.md) on this side. Its construction always includes a specified minimum cover of each unit. This holds also when the fan proof buys both spokes by default because all old pages were covered. Fix those unit choices.

On the graph consisting of $R$ and all the other remaining exceptional owners, the demand graph after the unit payments and the type 2 bases is a subgraph of the remaining pseudoforest. Apply the [demand argument](cycle.md) using the same unit payments. This costs at most two additional edges per exceptional owner. No triangle can require both constructions since a triangle using exceptional edges from both sides would join two components of $L$. Counting the first construction in full and only the extra payments of the second gives the required bound. Restoring all earlier deletions preserves it.

In particular one can use the ordinary graph 2-core of the initial $L$ in the test. A vertex of degree at most one can always be removed, possibly along with its neighbor, and recomputing links only deletes additional edges. After continuing until minimum degree at least two, the remaining graph is a subgraph of the initial 2-core. A component with more edges than vertices cannot come from a pseudoforest component. The rules can also remove high-degree vertices when strict expansion fails.

The [spectral example](cayley/proof.md) shows that even strict expansion of the required sets can coexist with many unpaid interactions. A cover that pays for many triangles through one vertex overcomes that obstruction.
