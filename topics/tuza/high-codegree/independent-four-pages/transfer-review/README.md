# Independent mathematical review of the three-wing transfer

**Verdict.** In a finite simple edge-minimal counterexample to Tuza’s conjecture with maximum degree at most eleven, book number at most five and at most five four-cliques through any edge, a triangle cannot have four common neighbors spanning one edge. The preceding theorem supplies the four-clique bound in the stated degree and book regime. The following non-blind, agent-assisted review checked the transfer to the ambient graph, all core literals, and the numerical checks described below. The full partition replay was assigned to a separate reviewer. There is no Lean or Rocq coverage.

## Complete neighborhoods and resource bounds

Write $C$ for the three triangle vertices and $A$ for the four common neighbors. Each pair in $C$ has the third center and all four tips as its five common neighbors. Thus a vertex outside the seven-vertex core meets at most one center. There are at most five private neighbors at each center. Its complete link is determined by the private vertices’ contacts with the four tips, their private–private edges, and the given seven-vertex core. A centered triangle outside the core belongs to exactly one wing. Every incident link degree is between two and five for an actual neighbor. A triangle-free edge can be deleted, and for an edge in just one triangle one can pack that triangle and buy its other two edges. Isolated padded slots can therefore represent absent vertices.

The two adjacent tips already have degree four, and the other two have degree three. Their total numbers of private contacts over the three wings are bounded by $7,7,8,8$. For the adjacent tips $a,b$, let $D_i$ be their common private neighbors in wing $i$. Four-cliques on $ab$ correspond to edges of its common graph. The three core centers supply three edges. Each element of $D_i$ supplies one more, namely its edge to its own center. Each edge within $D_i$ supplies another. These counted edges are disjoint, so the total of $|D_i|+|E(D_i)|$ over the wings is at most two. Any additional common vertices or any cross-wing edges between common vertices can only consume the remaining capacity. A resource leaf tests whether the relevant sum is at least one above the stated bound.

A local cone removed by the matching filter has a set of bought spokes and a matching whose rims hit every other centered triangle. Buy the matched rims and pack their centered triangles. The recorded size condition pays for this reduction. Each link contains edges of the known core. Hence any qualifying solution has a nonempty packing, even if isolated dummy slots occur. Dummy spokes, if selected, can be dropped. Counting edges induced by a spoke’s link-neighbors counts the four-cliques on that spoke, justifying the per-spoke exclusion.

## Mixing the two rules

A core recipe has an edge-disjoint packing $P$ of centered triangles and a set $X$ of selected edges. It buys every packed rim avoiding $C$, here the sole possible edge $ab$. Form the union $U$ of the edges of core triangles missed by $X$. The recipe requires $U$ to be disjoint from the packed edges. At each wing the blocked anchor spokes are those in $U$ or occupied by $P$. No wing may pack one of these spokes. Hence every missed core triangle stays untouched by the eventual packing. The prepaid mask consists of that center’s anchor spokes in $X$.

Both local rules add triangles on a matching of rims avoiding the blocked spokes and buy all matched rims. In the **selective rule**, it suffices to cover unmatched rims incident to a newly used endpoint or an endpoint blocked by the core. The implementation conservatively protects all blocked endpoints, including those that were only forbidden by a missed core triangle. Buying their endpoint spokes covers the required centered triangles. Under the **extended rule**, a wing may first pack one outer triangle with at least two private vertices and buy all three of its edges. Its contribution to $|X|-2|P|$ is one. Remove those three bought edges and cover all remaining centered wing triangles while packing the permitted matching. This covers triangles on the removed rims as well.

A wing’s chosen outer triangle and matched rims contain a private vertex on every edge avoiding its center. Consequently no two wing packings share an edge, and no packed outer edge can conflict with a core edge. Shared anchor vertices cause no such conflict. Every wing can independently use whichever of the two rules attains its smaller price. Off-center packed edges are bought in all cases. Every triangle on an unpaid packed spoke has been covered because that center’s induced link is complete. Unknown edges between wings or outside all three links impose no further coverage obligation. At a leaf with nonpositive total deficit, deleting the packed edges and applying edge minimality contradicts the counterexample assumption.

The constructor rejects the simultaneous empty core packing and empty core selection. If the core packing is empty but its selection is nonempty, a successful total budget implies a nonempty final packing. Excluding the simultaneous empty case may forgo a reduction and cannot create one.

## Checks and limits

In a separate generated-data audit, the reviewer independently encoded core edges and triangles, enumerated the core packings, and validated the 7,047 literal recipes and five resource inequalities. That audit checked all five resource coordinates on each of the 227,638 stored representative graphs. At every certificate node it selected actual graphs attaining both extremes of the three applicable group coordinates. The 390 selections gave 60 distinct wing graphs. On each graph the checker computed all 42 nonresource price coordinates used by the certificate.

The independent price routine enumerates the permitted outer triangle and the matching explicitly. For a given choice it finds a minimum vertex cover of the remaining required rims whose spokes are unpaid. These bought spokes realize the computed price. All 2,520 lower-of-two prices agreed. The selective rule was strictly cheaper 42 times and the extended rule 246 times. The remaining 2,232 were ties.

The Python witness generator also reconstructed a joint packing and cover at the three worst-coordinate representatives of each of the 28 literal leaves. It explicitly checked packing disjointness, the final budget, payment of every noncentral packed edge, and coverage of every triangle incident to any packed edge. Two examples used an outer triangle. The remaining eight leaves are resource contradictions. The price comparison samples wing graphs, and these explicit examples supplement the separate exhaustive partition and domain verification.

## Standalone replay of the 28 witnesses

From this review directory, run the following with Python 3.10 or later. The checker reads the compact witness file alongside it and uses only the standard library.

```sh
python3 -B check.py
```

It rebuilds the seven-vertex core and each of the three complete stars from its raw wing code. Each JSON line gives the three decision-group IDs in `leaf`, the three wing codes in `wings`, the core selection and packed-edge masks in `core`, and the explicit packing and selected edges in `packing` and `selection`. Core edges are indexed lexicographically on vertices zero through six. Vertices zero, one and two are the centers, vertices three through six are tips, and the unique tip edge joins three and four. The five private slots at center $c$ start at $7+5c$. The low twenty bits of a wing code list each slot’s four tip contacts. Its high ten bits give the private edges in lexicographic order.

The checker compares the packing against its core masks, verifies every selected edge, checks the core guard, and tests every triangle touching a packed edge. It also confirms that every unpaid packed edge touches a complete center. The replay checked 1,185 affected triangles across the 28 examples. Two examples packed an outer triangle. These examples illustrate distinct reduction leaves. The full product checker establishes coverage for all triples using the inequalities in the decision certificate.

For an installed review one level below the result folder, this command also verifies that the compact examples have precisely the literal leaf IDs and core masks in the product certificate.

```sh
python3 -B check.py --decisions ../decisions.json
```

[Compact witness data](leaf-witnesses.jsonl) · [Standalone checker](check.py) · [Recorded output](replay.txt)
