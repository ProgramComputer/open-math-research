# Which triangle packing and cover losses can occur on a prescribed boundary?

24 December 2026. [Independent agent-assisted review](review.md) passed. No formal verification or priority claim. This addresses a proof method for [Tuza’s conjecture](https://doi.org/10.1007/BF01787705). The inequality for all graphs remains open.

For a finite simple graph $J$, write $t(J)$ for its minimum triangle edge cover size and $p(J)$ for its maximum edge-disjoint triangle packing size. Fix a finite graph on a vertex set $B$ with edge set $L$. Require $J[B]=(B,L)$. Define the losses from deleting $X\subseteq L$ by

$$
a(X)=t(J)-t(J-X),\qquad b(X)=p(J)-p(J-X).
$$

Call $X$ legal if $L-X$ is triangle-free. We prescribe only the losses. We do not prescribe the absolute values of either optimum.

**Theorem.** The following conditions characterize the pairs of functions $(a,b)$ realizable by a single such $J$.

1. Both functions vanish at the empty set. Upon adding one edge each increases by zero or one.
2. For each $X\subseteq L$,

$$
a(X)=\max_{Y\supseteq X,\ Y\ \text{legal}}(a(Y)-|Y\setminus X|).
$$

3. For each $X\subseteq L$ and each triangle $T$ in $L-X$,

$$
b(X\cup E(T))\ge b(X)+1.
$$

If $L$ is triangle-free, only condition 1 remains. The realization can have arbitrarily high minimum edge codegree and vertex connectivity. If all edge subgraphs on $L$ satisfy Tuza’s inequality, we may also ensure that it holds on all edge subgraphs of $J$.

**Necessity.** One edge covers all triangles using it and belongs to at most one member of a packing. This gives condition 1. For condition 2 take a minimum cover of $J-X$ and add its boundary purchases to $X$ to get $Y$. The uncovered boundary must be triangle-free. The rest of that cover covers $J-Y$. Conversely a cover of $J-Y$ and $Y\setminus X$ cover $J-X$. For condition 3 append $T$ to a packing that avoids its edges.

## Two attachments that separate the objectives

Glue a graph onto a specified old edge $d$ by identifying the two ends of a designated edge with the ends of $d$ and making all other vertices fresh. There are no new triangles across the join. A cone over a triangle-free graph has packing number equal to the matching number of its base and cover number equal to the ordinary vertex cover number of its base. Each triangle is the cone over one edge. A paid base edge may be replaced by either incident spoke.

* Let $D$ be the cone over a five-cycle with one pendant vertex. Designate the spoke to that vertex. Then $(t,p)(D)=(3,3)$ and $(t,p)(D-d)=(3,2)$. The cycle requires three purchases and admits two disjoint edges. The pendant edge allows a perfect matching, and a minimum vertex cover of the cycle may include the pendant vertex’s neighbor.
* Let $E$ be the cone over a five-cycle. Designate any spoke. Then $(t,p)(E)=(3,2)$ and $(t,p)(E-d)=(2,2)$, by the corresponding numbers of the four-vertex path.

After attaching $D$, the minimum cover cost is the previous cost plus three. Indeed an internal cover avoiding $d$ costs three, and the triangles avoiding $d$ already cost three. For packing, one may insist that only $D$ use $d$. If an old triangle uses it, remove that triangle and switch from at most two new triangles to three. The resulting optimum is three plus the old optimum with $d$ unavailable.

After attaching $E$, the packing optimum is the previous one plus two, since one may pack two triangles without $d$. For covering, insist on purchasing $d$. Any cover omitting it already spends at least three inside $E$, and may replace those purchases by $d$ and two internal edges. Thus the new cover cost is three plus the old cover optimum with the triangles using $d$ discarded.

Each assertion remains valid for any boundary deletion when $d$ is outside $L$.

## Cover part of the construction

Apply the cover selector in [the terminal-set argument](boundary.md) to $f(Y)=|Y|-a(Y)$ on the legal sets. That proof uses the selector method of [Jansen and Wulms, Lemma 13](https://arxiv.org/pdf/1609.09304v1#page=8). Its result gives, for some $A$, minimum cost $A+|Y|-a(Y)$ with boundary trace exactly $Y$, and no illegal trace. Thus the cost after deleting $X$ is

$$
A+\min_{Y\supseteq X,\ Y\ \text{legal}}(|Y\setminus X|-a(Y))=A-a(X)
$$

by condition 2. For each boundary edge $e=uv$ the sole nonboundary triangle of this part containing $e$ is $uvp_e$. Attach $D$ at the private diagonal $up_e$ in the selector’s sequence $u,v,p_e,q_e,r_e,z,y_e$. The cover costs shift by $3|L|$. Ignoring triangles wholly in $L$, a maximum packing of this part may now avoid every boundary edge, by the switch for $D$. Thus its nonboundary packing number is constant under every deletion of boundary edges.

## Packing part of the construction

Temporarily omit all triangles wholly on the boundary. We construct an independent second part meeting the first only on $B$ and $L$. Its packing number will be $P-b(X)$ and its minimum cover cost will be constant, attained without buying boundary edges.

### A selector for independent sets

The selector adapts [Jansen and Wulms, Proposition 12 and Lemma 13](https://arxiv.org/pdf/1609.09304v1#page=8). For the standard independence-number transformations see [Lozin, §3.2](https://doi.org/10.1016/j.dam.2016.04.012).

Take a graph $Q$ with pairwise nonadjacent vertices $w_e$ for $e\in L$. For each subset $Y\subseteq L$ make an independent class of size

$$
h+|Y|-b(Y)
$$

where $h\ge0$ is an integer. Sizes are nonnegative by condition 1. Join distinct classes completely and join the class of $Y$ to precisely the $w_e$ with $e\in Y$. There are no further edges in $Q$. Delete the vertices $w_e$ for $e\in X$. A largest independent set uses at most one class. Using the entire class for $Y$ and all available nonneighbors gives

$$
h+|L|-b(Y)-|X\setminus Y|.
$$

By condition 1 the maximum is $h+|L|-b(X)$, attained by $Y=X$. For an empty class one can still choose the surviving $w_e$ with $e\notin Y$. Omitting every class and taking all remaining designated vertices gives $|L|-|X|$. If the class for $Y=X$ is empty, this last value attains the bound because then $h=0$ and $b(X)=|X|$.

Replace each original vertex of degree $d$ in $Q$ by a path of $2d+1$ vertices numbered from 1. Assign the incident edges bijectively to the odd positions other than 1. Each old edge becomes the edge joining its assigned positions. Call the new graph $Q'$. For each $w_e$, position 1 is its designated vertex. Deleting these positions for $e\in X$ changes the previous independent-set formula only by the constant $\sum d$. Indeed each path supplies at most $d+1$ vertices and only all odd positions can attain $d+1$. Paths attaining it encode an independent set in the surviving original graph. Conversely take all odd positions for that independent set and all even positions otherwise. The new graph is subcubic, and each designated vertex has degree at most one.

### A graph of actual triangles

For each vertex of $Q'$ make a primary triangle. At the designated vertex for $e$, use $e$ and one fresh tip. Every other primary triangle has three fresh vertices. Assign incident edges of $Q'$ to distinct sides of each primary triangle. At designated vertices reserve $e$ and one other side $d_e$, using only the third side for the possible incidence.

For each edge of $Q'$ let $uv,wx$ be its assigned sides. Its two primary triangles have disjoint vertex sets, since designated vertices are pairwise nonadjacent. Add the edges at distance one or two in the sequence

$$
u,v,i,j,k,\ell,w,x,
$$

where the four interior vertices are fresh for that sequence. The resulting six consecutive triples are exactly the added triangles. Indeed a triangle using a new vertex lies in that sequence because the interior vertices have no other neighbors. Among the old vertices of a sequence the only pairs sharing a new neighbor are the two assigned sides. Other old edges therefore create no extra triangles. Triangles with no new vertex are primary or wholly on the boundary. Two sequences cannot share a triangle edge, since their internal vertices are private and the assigned sides distinct. Consecutive triples in one sequence share an edge exactly when consecutive in the list of six.

Fix a selection of surviving primary triangles. A sequence contributes at most three packed triangles, or two if both its endpoint triangles were selected. These counts are attained by taking alternate available positions in the six-term list. Thus the optimum is $3|E(Q')|$ plus the maximum over selections of the number selected minus the number of edges inside that selection in $Q'$. This last maximum equals the independence number after deleting the indicated designated vertices. Remove one selected endpoint per internal edge to prove the upper bound. An independent set attains it. Deleting $X$ removes just the corresponding designated primary triangles among the triangles considered.

Finally attach $E$ to each $d_e$. This raises all packing numbers by a constant. Its cover rule allows us to discard the designated triangles before computing the remaining cover cost. No remaining triangle under consideration meets $L$, so this part has the required constant cover cost even if no boundary edge may be bought.

## Combination

Use disjoint fresh vertices in the two parts. A cover of the first part pays for all boundary triangles, while the second needs a fixed additional number of edges outside $L$ even if every available edge of $L$ has been purchased. This proves the requested loss $a(X)$.

Split any packing according to its triangles wholly inside $L-X$, say $R$, and the two other parts. With $S$ the union of the edges of $R$, the nonboundary packing number of the first part is fixed. That of the second is at most $P-b(X\cup S)$. Condition 3 applied successively gives

$$
|R|+P-b(X\cup S)\le P-b(X).
$$

Equality in the total upper bound follows by taking $R$ empty and using a first-part packing avoiding $L$. The loss is exactly $b(X)$.

## Hereditary inequality and arbitrarily high edge codegree

Before raising codegrees, every subgraph satisfies Tuza if every subgraph on $L$ does. To see this, whenever a triangle has an edge in no other triangle, delete its three edges. A residual packing extends by that triangle and a residual cover extends by its other two edges. In the attached cones the rim edges are private. Remove these triangles first. Then the original cover selector has private diagonals along the squared paths and private rim edges on the auxiliary cone. In the packing construction the internal triples of each sequence have private diagonals. Once these are gone, primary triangles have private sides outside $L$. Every assertion about a private edge persists in every subgraph in which the triangle survives. Only a subgraph on $L$ can remain with triangles. For triangle-free $L$ the same argument works after adding a fresh vertex adjacent precisely to $B$, by peeling those last terminal triangles on their now private bases.

For a positive integer $q$, attach on each original edge $d$ a complete tripartite graph with part sizes $q,q+1,q+1$, identifying $d$ with an edge between the two larger parts. Every edge is now on at least $q$ triangles. This attachment has both optima $q(q+1)$, even after deleting $d$. For the cover buy all edges from the small part to the first larger part. The triangles avoiding $d$ alone will already require that many purchases, by the packing below. For packing label the larger parts by residues modulo $q+1$, with the ends of $d$ both labelled zero. At each small-part vertex use a perfect matching between the larger parts given by a distinct nonzero cyclic shift. This packing avoids $d$. Thus the cover and packing increments are constant, regardless of whether the old part uses $d$. The argument also applies when the old edge itself has been deleted.

For the hereditary assertion use [Aharoni’s tripartite theorem](https://doi.org/10.1007/s004930170001), as [stated by Haxell, Narins and Szabó, v3, p. 2](https://arxiv.org/pdf/1401.0171v3#page=2). Every subgraph of a tripartite graph satisfies Tuza because its triangle hypergraph is tripartite by the three types of its graph edges. We use the one-edge case of [Cinna Davis’s interface transfer, small adhesions](https://github.com/1337isnot1337/solved-conjectures/blob/506fb71068ebeee2d568f1861599ae3337fbe8a7/research/tuza-conjecture/INTERFACE-RANKS.md). In any edge restriction of the join, compute the two packing numbers with $d$ removed. Their sum $r$ is attainable. If the actual packing number exceeds $r$, combine the corresponding two covers and buy $d$ for a cost at most $2r+1$. Otherwise neither side alone can gain by restoring $d$, since its improved packing could be combined with the other packing avoiding $d$. Thus the two unrestricted local covers cost at most $2r$ in total. This proves the hereditary assertion by adding the attachments one by one.

To ensure vertex connectivity at least $q$, first give each isolated vertex an edge to its own fresh leaf, and include an extra disjoint edge if there are no edges. These edges affect neither optimum. In every tripartite attachment choose its small part of size $q$, consisting entirely of fresh vertices. The union of the chosen parts is independent. Use this union as one part of a further complete tripartite graph with two other fresh parts of size $q$. No edge or triangle is shared with the old graph, and no extra mixed triangle arises since the chosen union was independent. Thus both increments are constant and the hereditary bound persists by additivity on disjoint triangle families with disjoint edge supports. After deleting fewer than $q$ vertices, all three parts of each complete tripartite subgraph remain nonempty. Each attachment still meets the last subgraph. These connected subgraphs together cover every remaining vertex, proving the assertion.

**Checks.** Run `python3 jointcheck.py` with Python 3.10 or newer and assertions enabled. This tests the construction before raising codegrees. It builds finite simple graphs and recomputes their actual triangles for every boundary deletion. Boolean variable elimination solves the two integral problems, minimizing the number of edges satisfying the triangle clauses and maximizing the number of triangles without a shared edge. Each elimination computes the exact conditional optimum over the eliminated variable. The test covers all 76 admissible pairs of loss functions on one edge, two adjacent edges, and two disjoint edges together, and two examples with the boundary a triangle. It reports 78 graphs and 312 traces.

For testing with two or three boundary edges the implementation uses $h=0$ in the independent set selector and takes the class size parameter in the cover selector equal to $\max f$ instead of strictly greater. In the latter case a missing class at $Y=X$ means $f(X)=\max f$. The empty unpaid selector set of the cover proof then attains the same minimum. Thus this change also preserves the formulas.

**Limit.** No small upper bound on $2p(J)-t(J)$ is supplied. In particular this construction does not realize arbitrary normalized profiles by tight graphs. The [numerical obstruction](obstruction.md) explains why that distinction matters.
