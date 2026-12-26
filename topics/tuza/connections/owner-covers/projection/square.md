# Exterior packings at edge-disjoint four-cliques

26 December 2026 UTC. **Superseded.** The cover criterion here has no nonempty examples. See the [packing bound](obstruction.md) and [current results](README.md). [Independent review](square-review.md).

Use a family of $p$ four-cliques with pairwise disjoint edge sets in a finite simple graph $G$. In each choose two opposite edges as diagonals. Assume both are sealed, meaning that every triangle on either diagonal is inside that same four-clique. Call these cliques squares and their four other edges sides. Triangles outside all squares are exterior. Different squares can share a vertex.

Write $b=\nu(G)$ for the largest number of edge-disjoint triangles, and $\tau(G)$ for the smallest number of edges hitting every triangle. Suppose **some maximum packing $P$ consists entirely of exterior triangles**. We prove

$$
4p\le 3b,\qquad
p\ge 12b/17\ \Longrightarrow\ \tau(G)\le 2b.
$$

The exterior triangles may intersect arbitrarily through ordinary edges, those outside all squares. They need not all come from the packing. No assumption is made on the number or arrangement of triangles meeting $P$ in just one edge. In particular the argument also applies to a maximum packing with no such triangle, in the setting in which every contact lies in one of these alternating squares or in an unrelated residual system.

## 1. Resources and opposite sides

Assign one resource to each ordinary edge, and one resource to each pair of opposite sides of each square. A projected triangle lists the three resources of an exterior triangle. These resources are distinct since a triangle using two sides of a square lies inside it. A packing of projected triangles means disjoint lists.

Every projected packing can be enlarged in $G$ by $p$ triangles. In each square select one unoccupied side of each resource. They are adjacent, hence form a face with a sealed diagonal. All these faces are available simultaneously.

Consider the graph $D$ with vertices $P$ and adjacency when two triangles use opposite sides of one square. Its maximum degree is at most three. On selecting an independent subset of $D$, we get a projected packing. A triangle of $P$ can use at most one side from any given square.

In fact two distinct exterior triangles share at most one resource. If they share an actual edge and use opposite sides of a square, those sides contain an endpoint each of the shared edge. This puts both triangles inside the square, a contradiction. If they use opposite sides of two squares, the shared vertex of their two sides in each triangle must belong to both squares. There is only one such vertex, since squares are edge-disjoint. This is impossible as opposite sides are disjoint. Two shared actual edges would give the same triangle.

## 2. The four-vertex components

Let $c$ be the number of four-clique components of $D$. All other components, with $u=b-4c$ vertices in total, admit a proper three-coloring by Brooks's theorem. Choose an independent set $A$ among these $u$ vertices of size $a\ge u/3$. From the $c$ exceptional components choose one triangle each. This gives

$$
b\ge p+c+a,\qquad x=b-p-c\ge a\ge u/3.
$$

In particular $3b-4p=4x-u\ge0$.

Call the six resources represented by the six edges of an exceptional component its internal resources. They are all distinct since each can be used by just two triangles of $P$. They lie in six distinct squares. To see this, the four triangles of the component are vertex-disjoint. In fact triangles using opposite sides of a square cannot have the same outside tip, since this would provide an exterior triangle on a sealed diagonal. A square with two resources from one component would need to contain two sides from a single triangle, or sides from four vertex-disjoint triangles. Neither is possible.

Any exterior triangle other than the four triangles in this component uses at most one of its internal resources. Indeed each of the two sides representing such a resource belongs to one of those four triangles. Two incident sides from them would have to belong to the same triangle, uniquely determined by the two sides.

## 3. Keep one triangle available per component

Start with the projected packing $A$. Append exterior triangles other than the $4c$ exceptional members of $P$, one at a time, maintaining disjoint resources. Maintain also that in each exceptional component at least one of the four triangles avoids all resources used so far. Continue until no further triangle can be appended under these two conditions. Write $r$ for the number appended.

The surviving choices, one in each component, are independent of one another, so we can append $c$ triangles followed by the $p$ square faces. Hence $r\le x-a$.

For each component let $j$ count its internal resources used by the $r$ appended triangles. These resources are edges of a four-clique missing at least one vertex, so $0\le j\le3$. Mark every used resource, including those of $A$. In addition mark an internal resource if adding it to the used ones would leave no surviving vertex of that component.

The number of marked internal resources in a component is at most $0,2,5,6$ for $j=0,1,2,3$, respectively. For one edge the additional mark is its opposite edge. For two edges sharing a vertex, the additional marks are the three edges at the sole surviving vertex. For three edges the remaining edges are likewise all marked. In every component with $j>0$ the marks touch all four vertices.

Every exterior triangle except possibly the four packing members of a component with $j=0$ meets some mark. Indeed a nonexceptional triangle missing all used resources could be appended unless it kills all surviving choices of some component. It has at most one internal resource there, which would then have been marked. Here and below “nonexceptional” includes triangles outside $P$.

## 4. A cover by random orientations

In each square independently buy both sides of a uniformly random resource. This covers every internal face at cost $2p$. Buy each marked ordinary edge, and both sides of each marked square resource if not already bought. Each marked resource adds one in expectation, regardless of whether the other resource of the same square was marked too.

Each of the four members of a component with $j=0$ has three sides in three distinct squares. It is missed with probability $1/8$. Pay one additional edge for each missed member.

In a component, the internal mark count plus the expected additional payments is at most $1/2+ (9/4)j$. Indeed the four bounds are $1/2,2,5,6$. The remaining marks come from $A$ or appended triangles and cost one per occurrence, so the total expected cost is at most

$$
2p+c/2+3a+(27/4)r.
$$

As $r\le x-a$ and $a\ge u/3$, subtracting $2b$ gives at most

$$
-3c/2+(19/4)x-(5/4)u.
$$

Writing $\delta=3b-4p=4x-u$ and $4c=b-u$ this is

$$
(-6b+19\delta+5u)/16\le(-6b+34\delta)/16
$$

because $u\le3\delta$. Hence it suffices that $3b\ge17\delta$. In particular $p\ge12b/17$ suffices. $\square$
