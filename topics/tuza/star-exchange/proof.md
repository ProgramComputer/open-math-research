# What an exchange at one tip would imply

Let $\tau$ be the minimum number of edges hitting all triangles, and $\nu$ the maximum number of edge-disjoint triangles. Let $G$ violate $\tau\le 2\nu$, but assume the inequality holds after deleting any nonempty set of edges.

## Necessary exchange failure

Delete any two distinct edges. A packing and cover witnessing the inequality in the remainder extend to a packing of the same size and a cover with at most two more edges in $G$. If the packing were smaller than a maximum one in $G$, comparing that maximum with the extended cover would give the inequality in $G$. Thus a maximum packing can omit any prescribed pair.

Now delete $uv$ for a triangle $uvx$. Apply the previous paragraph to $uv,vx$ and to $uv,ux$. Each witness is maximum after the single deletion, and the new maximum equals $\nu(G)$. Every such packing uses at least one of $ux,vx$, since otherwise restoring $uv$ permits appending $uvx$. This proves both exact single-spoke patterns occur.

At each of the two terminals, a packing uses an even number of incident edges. A triangle contributes zero or two, and distinct triangles have disjoint edge sets. The symmetric difference of two such sets has even size. When switching from the first pattern to a packing omitting $ux$, the two terminals change at $ux$ and $vx$ respectively. Each therefore changes on at least two edges. Their stars in $H=G-uv$ are disjoint, proving the lower bound of four.

## Why just one small exchange would suffice

Record, for each maximum packing of $H$, the set of used edges in the two stars. Suppose that for one tip there exist sets $A,B$ with the opposite single-spoke patterns and one can toggle $ux$ in $A$, possibly toggling one more edge in the symmetric difference, to obtain another feasible set. The change would omit $ux$ and have size at most two. The bound just proved rules it out. Thus an exchange statement of this kind on the relevant tight residuals would imply the full conjecture. Ordinary matching exchange alone does not apply because both star matchings must coexist with a packing in the rest of the graph.

A related sufficient condition asks for one maximum packing and one minimum cover of $H$ such that all packed edges in the two stars are in the cover. Indeed $\tau(H)=2\nu(H)$, since restoring a single edge costs at most one. Any minimum cover must miss both spokes at some common neighbor, or it would cover $G$ too. If it contained all the packed spokes, those two missed edges would permit an additional triangle. This is an unresolved approach. The Lean statement concerns only the necessary condition above.
