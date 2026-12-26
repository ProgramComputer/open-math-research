# Necessary exposures in a smallest exceptional graph

Proposed continuation of [the near-tight core reduction](bipartite-core.md), 26 December 2026. Assume Shi's joint assertion on every subgraph. A graph here is exceptional if it is near-tight with $r\le\nu-2$ and its unique unclassified triangle component is not a five-wheel. Take such a graph $W$ of minimum edge count. It consists of one triangle component by additivity and the removal of classified components. Ignore isolated vertices.

In a unit $U$ call an edge exposed when it belongs to a triangle of $W$ outside $U$. Recall that units are four-cliques of rank one or five-cliques of rank two.

**Theorem 1.** Every maximum packing inside $U$ uses at least one exposed edge. In particular the exposed edges of a four-clique cannot all have a common endpoint. Those of a five-clique cannot be contained in a four-cycle.

The intuition is that a packing avoiding all exposures can be taken out without disturbing the rest of the triangle packing problem. The corresponding cover price is usually smaller than twice the removed packing, because of a shared edge. The point of the proof is to handle smaller remainders in which *no* minimum cover can use such an edge.

**Proof.** Suppose a maximum packing inside $U$ avoids all exposed edges. Write $S$ for these edges, $k$ for the rank of $U$ and $h=\nu(W)$. The set $S$ is nonempty since $W$ is a single unclassified component. For a four-clique $S$ lies in a star. For a five-clique it lies in the four-cycle left by the two packed triangles. In particular $S$ is triangle-free.

Delete the edges of $U$ except $S$, obtaining $B$. We may append the $k$ packed triangles of $U$ to any packing of $B$ and extend any triangle cover of $B$ by a minimum cover of $U$. Thus $\nu(B)=h-k$ and $B$ is near-tight or classified. All edges of $S$ remain on triangles of $B$ because every external triangle uses at most one edge of $U$. Each unit of $B$ contains at most one edge of $S$ since it meets $U$ in at most two vertices.

### Excluding a classified remainder

For $k=1$ the classified remainder alone would give rank $h-1$. For $k=2$ and $|S|=1$ we could add a four-clique of $U$ avoiding that edge to the classified collection, again obtaining rank $h-1$. For $k=2$ and $|S|\ge2$ pay any two exposed edges in the separate components of $B$ containing them. A minimum cover of the five-clique can include any two edges by partitioning its vertices into a triple and a pair. Combining the covers would therefore give $\tau(W)\le 2h-2$.

### Edges absent from all minimum covers

Hence $B$ is near-tight. We use two consequences.

1. No edge in $S$ occurs in any minimum cover of $B$. Otherwise pay it also in a minimum cover of $U$ to save one from $2h-1$.
2. By minimality either the unclassified component of $B$ is a five-wheel or $r(B)=\nu(B)-1$. In the latter case every maximum-rank collection in $B$ must use an edge of $S$, or adjoining $U$ would give rank $h-1$.

Every edge of an isolated unit or five-wheel belongs to a minimum cover there. Thus every member of $S$ lies in the unclassified component, which has rank one short of its packing number.

If an edge $g$ of $B$ is unavoidable, the units of $B-g$ have total rank $\nu(B)-1$ by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). But any one edge in those units can be paid in a minimum cover of $B$ by also paying $g$. This contradicts the two consequences above.

### Two cliques sharing an edge

Use the shapes in Lemma 5 of [the core reduction](bipartite-core.md).

* In a five-clique missing an edge, every edge belongs to a minimum cover, as in that lemma.
* For a central four-clique with at least two attachments, the attached and isolated units give maximum rank. Any one of their edges can be paid in a minimum cover. Indeed use a different attachment and pay its shared edge in both that attachment and the central clique to obtain the saving of one.

Thus only two cliques $D,V$ with one shared edge $l$ remain. A minimum cover can pay $l$ in both units. It may therefore pay any prescribed edge in a five-clique among them. If either is a five-clique, take that clique in full and avoid $l$ in the other clique by dropping it when it has order four or downgrading it to order four otherwise. This gives maximum rank including the isolated components and avoids $S$, a contradiction.

Both $D,V$ therefore have order four. Each meets $S$, since either could be used for maximum rank together with the isolated units. Each edge in $S$ meets $l$ but is different from it, since we could pay $l$ together with its opposite edge in either four-clique. At most one endpoint of $l$ belongs to $U$, as otherwise $l$ would itself be retained in $S$. Thus the edges in $S$ from the two cliques have the form $ab,ac$ with $l=ad$, where $d$ lies outside $U$. But $bcd$ would expose $bc$ in $W$. This makes a triangle in $S$, a contradiction. $\square$

For example, a vertex with a triangular link component forces each edge of that link triangle to have another triangle outside the resulting four-clique. Indeed the three edges at the vertex have no external triangles, and every proper subset of the opposite triangle lies in a star. This leaves the case where all three opposite edges are exposed.

**Corollary 2.** Every four-clique or five-clique in $W$ has at least three exposed edges.

**Proof.** In a five-clique any two edges can be included in a four-cycle. In a four-clique the only remaining case has precisely two exposed edges $e,f$ opposite one another. Repeat the proof with only $e$ retained in $S$. Pack a face avoiding $e$. For covers use $e,f$ as the minimum cover of $U$, so all triangles lost on deleting $f$ are also covered. As before $B$ cannot be classified by the rank bound, and no minimum cover of $B$ may use $e$. All arguments through the case of two cliques with one shared edge still apply. The final case would require different edges of $S$ in the two four-cliques off their intersection, impossible since $S$ is now a singleton. $\square$
