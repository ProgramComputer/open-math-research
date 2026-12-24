# A two-terminal construction with one prescribed unused edge per large clique

**Reviewed partial theorem, 24 December 2026.** [Result and scope](README.md) · [Independent agent-assisted review](glue-review.md) · [Finite check](glue_check.py)

Formal verification is ⬜ None. We use the [exterior-clique argument](proof.md) and its [extension to books](books.md). As there, a spoke joins one of the specified terminals to the exterior. Buying an edge means putting it in the cover, and a packed edge may also be bought.

**Theorem.** Let $u,v$ be two distinct vertices of a finite simple graph $G$, possibly adjacent. Suppose the graph $J=G-\lbrace u,v\rbrace$ has an ordered family of edge sets $F_0,F_1,\ldots,F_r$ with the following properties.

1. The union is $E(J)$, and every triangle of $J$ is contained in some $F_i$.
2. Every component of the triangles of $F_0$, where adjacency means sharing an edge, has edge support a clique or a book. An arbitrary triangle-free graph and the empty graph are allowed for $F_0$.
3. For $i\ge1$, let $V_i$ be the set of endpoints of the edges in $F_i$. The graph with vertex set $V_i$ and edge set **exactly** $F_i$ has order at least five. Among all pairs in $V_i$, at most one pair in total may be absent from $F_i$ or belong to an earlier $F_j$.

In particular, a pair absent from $F_i$ counts as missing even if it is an edge of $J$ in some other piece. Equivalently, writing $U_i=\bigcup_{j\lt i} F_j$, the condition on pairs is

$$
\left|\binom{V_i}{2}\setminus (F_i\setminus U_i)\right|\le 1.
$$

**Conclusion.** Then $\tau(G)\le2\nu(G)$. If $u,v$ are nonadjacent and $\tau(G)=2\nu(G)$, some maximum packing and some minimum cover have every packed spoke in the cover.

The reason for the ordering is that we can process the last piece while reserving one interior edge. Many later cliques may share the same earlier edge, or different edges of one earlier clique. The hypotheses hold in particular if we start with a graph as in (2) and repeatedly add a new clique on at least five vertices using fresh vertices except for the two ends of one old edge. We can allow any additional vertex identifications for which (1) and (3) still hold.

## Reduction

Apply the following lemma successively in decreasing order of $i$, from $r$ through $1$. Use all currently available spokes into the piece. If a pair is shared with an earlier piece, forbid it in the packing. If a pair is absent, temporarily complete the clique and forbid that pair. When neither occurs choose an arbitrary edge to forbid.

In the completion case remove the missing edge from the local cover. No triangle of the original piece depended on it for coverage. Any triangle of $J$ using that pair as an actual edge lies in another piece by hypothesis 1. Similarly, a terminal triangle on that exterior edge can be handled by a piece containing it.

Buy every packed spoke and make all bought spokes unavailable. Any triangle using an unavailable spoke is already covered. A packing chosen now avoids all earlier interior edges and all previously used spokes. Conversely, all previously chosen packings avoided the edges of this piece. The packings therefore combine without conflict. The covers may overlap, which can only lower the combined cost.

Once $F_0$ remains, apply the [small-block construction](proof.md) and [book extension](books.md), with earlier payments still in place. In particular, handle $uv$ once at the very end. The clique lemma below can also be used on the cliques of $F_0$ of order at least five. Write $P,W$ for the combined packing and cover. We have

$$
\tau(G)\le |W|\le 2|P|\le 2\nu(G).
$$

If $uv$ is absent and $G$ is tight, all inequalities are equalities. No unpaired exceptional block could have survived since it would have saved a unit. Hence every packed spoke belongs to $W$, and both optima are attained.

## Clique lemma

Let $C$ be a clique of order $n\ge5$ and $e=ab$ a specified edge of $C$. Add two nonadjacent terminals $u,v$ with arbitrary neighbor sets $A,B\subseteq C$. There is a packing avoiding $e$ and a triangle cover of cost at most twice the packing size, with all packed terminal spokes in the cover.

Throughout, a matching on $A$ means that we pack its edges with tip $u$ and buy both spokes of every such triangle. Use a matching on $B$ similarly with tip $v$. This operation pays for itself. The two matchings must avoid the same edge $e$, avoid the interior packing, and have no common edge. The remaining neighbors of each terminal are those whose spokes have not been bought. It suffices to fit each of the two remaining lists in one part of a split $X,Y$ of $C$, then buy all edges internal to the parts. Indeed the unbought edges of $C$ are bipartite, and every terminal triangle whose two spokes are unbought uses an edge internal to one part. When using this rule each list can choose its own part.

### Orders five and six

**Order five.** Reserve a four-cycle containing $e$ for matching choices. Its complement in $C$ consists of two edge-disjoint triangles, which we pack. Their common tip is the vertex outside the cycle, and their opposite edges are its two diagonals. This pays for the four edges internal to any $2+3$ split. We choose the four-cycle as needed. Assume $|A|\ge |B|$.

* If $A=C$, take the two disjoint cycle edges adjacent to $e$ for $A$. If $|B|\ge4$, choose the cycle so that the edge opposite $e$ lies in $B$ and use that edge for $B$. This is possible since $B$ has at least two vertices outside $e$. The remaining lists have sizes one and at most three. A singleton can lie on either side, so the second list fits in a part of size three.
* If $|A|=|B|=4$, use one cycle edge distinct from $e$ for each list. To see that this is possible, suppose one can choose distinct endpoints of $e$, say $a\in A,b\in B$. Choose distinct $c\in A\setminus\lbrace a,b\rbrace$, $d\in B\setminus\lbrace a,b\rbrace$. Use $ac,bd$ in the cycle $acdba$. Otherwise both lists contain only the same endpoint $a$ of $e$ and all three vertices outside $e$. Take two of these vertices $c,d$ and use $ac,cd$ in the same cycle. The remaining lists are pairs. They fit in different parts if disjoint, and together in one part of size three otherwise.
* If $|A|=4$ and $|B|=3$, there are at least two vertices of $A\cap B$. Choose an edge in $A$ so that the remaining pair lies in $B$. If the only possible choice of matching edge is $e$, then $A\setminus B=\lbrace a,b\rbrace$. Use the pair in $A\cap B$ instead, leaving a pair disjoint from $B$.
* In the remaining cases use one edge of $A$ different from $e$ if $|A|\ge3$, and none otherwise. If $|A|=3$ its remaining singleton can be placed regardless of $B$. Otherwise both remaining lists have size at most two. In these last two cases any one chosen matching edge and $e$ belong to a common four-cycle.

**Order six.** Any perfect matching of $C$ can be reserved while packing four interior triangles. Label the three pairs by $i=1,2,3$ and their two members by bits. Use the four triples with one vertex per pair and even bit sum. This pays for all six edges internal to a $3+3$ split and two more spokes. Take the perfect matching to contain $e$ and assume $|A|\ge |B|$.

* If $A=C$, partition $C\setminus\lbrace a,b\rbrace$ into pairs $P,Q$. Use $P$ for $A$. When $|B|\ge4$, choose $Q\subseteq B$ and use it for $B$. Split into $P\cup\lbrace a\rbrace$ and $Q\cup\lbrace b\rbrace$. One extra spoke at $u$ suffices, as does one at $v$. This last statement holds also when $|B|\le3$, since in any split at most one vertex of such a list lies on its smaller side.
* If $|A|\le5$ and $A$ contains a pair outside the ends of $e$, take it for $A$ and complete it with $e$ to the reserved matching. Fit the remaining list of size at most three into one part. The smaller portion of $B$ has size at most two, and we buy those spokes. If $A$ does not contain such a pair then both lists have size at most three, so one extra spoke per terminal suffices with any split.

### A matching fact

For any two sets of vertices in a clique, we can choose edge-disjoint matchings, one on each set, leaving at most two unmatched vertices in total, counting the two sets separately.

For even sizes, choose the smaller matching perfect. If the larger set has size at least four, extend the forbidden edges inside the larger set to a perfect matching there. List its edges cyclically in arbitrary directions and pair the head of each edge with the tail of the next. If the two sets are the same pair, match just one copy and leave two vertices unmatched on the other side. For even sizes at most two, the other nonempty case consists of two distinct pairs, each usable as a matching edge. An empty set uses no edge. For odd sizes remove one vertex from each odd set. If the even remainders would be the same pair, change one choice of removed vertex, which is possible since the original odd set then had size three.

### Orders seven through nine

**Order seven.** Take a split with $|X|=4$ and $Y=\lbrace a,b,c\rbrace$. Use the three perfect matchings on $X$ with the three different tips in $Y$. These six triangles avoid $e$, and pay for the nine edges internal to the split plus three more spokes.

On each of $A\cap Y,B\cap Y$ choose one matching edge different from $e$ if possible, using distinct edges for the two lists when possible. If both lists offer only the same edge, each has size two and leaving one list unmatched costs two spokes. Otherwise a matched list leaves at most one spoke, and a list without an available edge has at most two. Thus three more spokes suffice unless both lists on $Y$ equal $\lbrace a,b\rbrace$. Choose $c$ in at least one list whenever possible. The only remaining case is $A=B=\lbrace a,b\rbrace$, when the two lists already fit in $Y$ and no spoke must be bought.

**Order eight.** A prescribed perfect matching can be left unused by a packing of eight interior triangles. On nine points labelled by the pairs of residues modulo three, take the twelve lines in the four directions $(1,0),(0,1),(1,1),(1,2)$. Each pair lies on one line, since its nonzero difference is a scalar multiple of exactly one direction. Removing one point leaves eight triangles, with the four unused pairs forming a perfect matching. Relabel as required.

Take $|X|=|Y|=4$ with $a,b\in X$. The eight triangles pay for the twelve edges internal to the split and four more spokes. If the lists inside $Y$ have total size five or six, use one edge in the larger list. If their total size is seven or eight, one list is full and the other has at least three vertices. Use a pair from the latter and the complementary pair from the former. These disjoint edges together with $e$ extend to a perfect matching to be left unused in the interior packing. At most four spokes in $Y$ remain, including the cases of total size at most four. Buy them.

**Order nine.** Use the twelve lines above, dropping the line through $e$. Take a part $Y$ of size four containing both ends of $e$ and a part $X$ of size five. The eleven triangles pay for sixteen edges internal to the split and six spokes. Buy all spokes to $Y$ if there are at most six. Otherwise one list contains all of $Y$. Choose the third point of the dropped line to be in $Y$ by relabelling. Use one of the two edges of that line other than $e$ for the full list and buy the remaining at most six spokes separately.

### Order at least ten

Use the split and interior packings of [the table for larger cliques](proof.md#larger-blocks), placing both ends of $e$ in $X$. Let $m=\lfloor n/2\rfloor$. Apply the matching fact on $A\cap Y,B\cap Y$. The at most two unmatched spokes to $Y$ can be bought separately. This leaves all unbought spokes in $X$. We check the budget after accounting for $e$.

* If $m$ is odd and $n=2m$, the construction uses $m-1$ of the $m$ perfect matchings of $X$. Omit the one containing $e$. The spare budget $m-2$ is at least three.
* If $m$ is odd and $n=2m+1$, discard the one packed triangle using $e$. The spare budget drops from $m$ to $m-2\ge3$.
* If $m$ is even, discard at most one packed triangle through $e$. The budget deficit is at most four, including the extra spokes. There are at least six vertices in $Y$. The union of the two matchings on $Y$ consists of paths and even cycles, since their edges alternate. Color this graph bipartitely with equal class sizes. Each cycle and each path with an even number of vertices contributes equally to both classes. There are an even number of paths with an odd number of vertices, including isolated vertices, since $|Y|=m$ is even. Alternate which class receives the extra vertex on those paths. Each class has at least three vertices, so pack one interior triangle in each. No used matching edge is repeated, and the original interior packing had no edge within $Y$. These two additional triangles restore the entire budget.

This proves the lemma and completes the reduction. The lemma uses only the numerical table and elementary matching construction from the large-clique argument. The theorem also uses the clique and book proofs for the initial piece. No computation is required.
