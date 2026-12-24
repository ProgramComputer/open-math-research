# Extension to exterior books

**Reviewed partial theorem, 24 December 2026.** [Result and scope](README.md) · [Independent agent-assisted blind review](report.md) · [Ordered pieces](glue.md)

Formal verification is ⬜ None.

Use the hypotheses and definitions of [the two-terminal construction](proof.md), except for the condition on $J$. Join two triangles of $J$ if they share an edge. Suppose the union of the edges of the triangles in each connected component is exactly the edge set of a clique or a book. A book consists of one central edge $ab$ and the rim edges $at,bt$ for all vertices $t$ of a nonempty tip set $T$ excluding $a$ and $b$. Its triangles are exactly the triples $abt$. Then $\tau(G)\le2\nu(G)$. If $G$ is tight and $uv$ is absent, a maximum packing and minimum cover can be chosen together with all packed spokes in the cover. This allows arbitrarily many triangles on a shared edge, including induced diamonds.

Take the edge supports of those components as blocks and give every remaining edge its own block. The original proof for cliques applies. Here are all the changes required for books. The proofs use only the block edges. Distinct blocks have disjoint edge sets, and every triangle of $J$ belongs to a single block by construction.

## Local construction

Only books with $d=|T|\ge2$ remain to be considered. Reserve one triangle based on $ab$ inside the book and pay for $ab$, leaving one unit to spare. We will choose its tip after selecting terminal triangles so that its two other edges are unused.

For each row, indexed by a terminal $h$, let $D_h$ be its available neighbors among the two ends $a,b$ and $T_h$ its available tips. Terminal triangles on $ab$ are already covered. The rest correspond to all the pairs in $D_h\times T_h$. Unless both rows force the same single pair, take a matching in each rectangle that saturates the smaller side. Pack the corresponding terminal triangles and buy all packed spokes. This covers every pair in the rectangle because one side is fully paid. The matchings in the two rows must avoid using the same rim edge.

To justify the last requirement, first make the smaller matching, say of size $r$. If the larger matching needs size two, it has both centers and at least two tips. Choose any two tips. Among the two perfect matchings into them, one avoids the first matching, since its forbidden edges within the selected rectangle are themselves a matching. If both sizes are one, one can take distinct pairs unless both rectangles are the same singleton. In the singleton case instead buy that rim edge with the spare unit, using no matching edges. A matching of size zero creates no conflict.

If any tip was unused, pack the interior triangle there and finish. Otherwise at most four matching edges together use all $d$ tips. If some tip was used just once, drop that matching edge and pack the interior triangle at its tip. The dropped triangle no longer contributes two units to the budget, and we withdraw the two spoke purchases for that triangle. Its row is now missing just one vertex of its formerly saturated side. Buy the spoke to this vertex with the spare unit. The other row is unchanged.

If every tip was used twice, $2d\le4$, forcing $d=2$ and both rows to have used two matching edges. This is precisely the additional exceptional configuration, a diamond fully available to both terminals. In this case the processing procedure postpones the block.

## Pairing and final savings

Two intersecting exceptional blocks can have two common vertices only if both are diamonds and the shared vertices are the tips of both. If a pair of shared vertices is an edge of one block, then either it is an edge of the other block, impossible, or it is the nonedge between the two tips of a diamond. But the two tips of a diamond have a common neighbor in the diamond. That triangle would put the edge in the diamond’s own component, again impossible.

When an exceptional diamond shares a single vertex $x$ with the other exceptional block, omit $vx$ and require $ux$ bought, or interchange $u,v$ if necessary.

* If $x$ is a tip, call the other tip $y$. Pack $uay,vby,abx$. Buy all four packed spokes, $ab$ and $ux$.
* If $x=a$, call the tips $y,z$. Pack $uay,vby,abz$. Buy all four packed spokes, $ab$ and $ub$.

In each case the row at $v$ lacks $vx$ and the available terminal triangles are covered. When $x$ is a tip the unbought lists are contained in $\lbrace b\rbrace$ and $\lbrace a\rbrace$, respectively. When $x=a$, both are contained in $\lbrace z\rbrace$. The first case pays $ux$ out of the spare unit. In the second case $ux$ is already a packed spoke.

If both exceptional diamonds share tips $x,y$, assign $ux,vy$ to the first and $vx,uy$ to the second. In the first pack $uax,aby$, buy both of its packed spokes and buy $ab,vy$. The other two tip spokes are omitted here. Use the analogous assignment in the second diamond with $u,v$ interchanged and its own central edge. Each omitted spoke is paid by the other block. In the first block the two unbought lists, after those payments, are contained in $\lbrace b\rbrace$ and $\lbrace a,b\rbrace$. The only remaining possible pair is covered by $ab$. Interchanging the terminals gives the same check for the second block. After processing either kind of pair, resume the procedure with the updated available spokes.

For an unpaired exceptional diamond with tips $x,y$, pack $uax,vbx,aby$ and buy all its five interior edges. This saves one unit without the spoke requirement. The [final step for cliques](proof.md#processing-the-blocks) handles $uv$ once and gives the same inequality and the same conclusion in the tight nonadjacent case.
