# An odd cycle of two-tag paths and a family requiring base switches

Research example for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Use the notation of [the propagation argument](propagation.md) and [the path test](paths.md). [Independent agent review](../path-review/REVIEW.md). No Lean or Rocq proof.

## The 21 owners

Let $`a,b,c,d,e,f`$ be the heads of a hexagon in cyclic order. All other lowercase letters in the array are distinct additional heads. Capitals are exterior tips. Include every edge of the following packed triangles.

$$
\begin{array}{rrrrrr}
abD & bcF & bgA & bhC & biG & bjH \\
cdI & deJ & dkC & dlE & dmK & dnL \\
efM & faN & foE & fpA & fqO & frP \\
asA & ctC & euE
\end{array}
$$

Here $`M`$ in a triangle is the name of a tip. The matching consists of $`DF,IJ,MN,AC`$. Include those four edges and the following ordinary labels. Add no further edges.

$$
DA,FC,GA,HC,\qquad IC,JE,KC,LE,\qquad ME,NA,OE,PA.
$$

**Rank check.** All legs are packed. There are no triangles entirely on the heads or entirely on the tips. Thus every triangle in $`F`$ uses two packed legs and $`\nu(F)=\nu(F-M)=21`$.

In $`K=(F-M)+xU`$ each contact forces one lost base. For instance, either choice on label $`DA`$ blocks both $`abD`$ and $`abA`$. It also blocks the only exterior triangle on a pendant base, namely $`asA`$ or $`bgA`$, according to the chosen head. These two bases cannot both be kept at $`x`$ since they share this head. The same argument holds on all six labels incident with the tips of the hexagon owners. Each of the six remaining ordinary labels gives one contact blocking the exterior triangles on two pendant bases sharing a head. Again at least one base must be lost.

The pairs of bases charged to contacts of the packing are disjoint. Each hexagon base is assigned only by its own label. Each pendant base would require a contact using the same leg at its non-leaf head. Therefore the number of contacts is at most the number of missing bases, giving $`\nu(K)=21`$.

## Why the grouping step matters

The only thick legs are $`aA,bA,fA`$, $`cC,bC,dC`$, $`eE,dE,fE`$. Each initially has two ordinary contacts. Each hexagon owner carries the same ordinary label at both its legs. The alternate arcs on a hexagon owner lead to the already thick legs. All other owners see no alternates. Thus $`s=12`$, $`t=9`$ and the graph of thick legs is a connected graph with nine vertices and nine edges.

Before purchasing any thick groups, the thin forest has three two-edge trees, six one-label components each containing one thin owner, and one isolated label $`AC`$. The first two-edge tree is $`DA,DF,FC`$ with owners $`abD,bcF`$. A weak gain in it must take $`bDF`$ and both end choices, since no contact on these labels bypasses the corresponding thin owner. The opposite-leg condition forces $`aDA,cFC`$. This gives a gain with tags $`a,c`$. The other two paths similarly have tag sets $`\{c,e\}`$ and $`\{e,a\}`$. The isolated label $`AC`$ gives one further gain with tag $`b`$. The six one-label components with one thin owner have $`n=m`$ and are paid outright.

The minimum hypergraph cover size is three. The three two-tag edges require two vertices, and the extra edge is disjoint from them. The maximum matching size is two since the two-tag edges meet pairwise. This disproves equality in the ungrouped test. In fact the gain contacts at a repeated tag use the identical thick leg, so insisting only on disjoint contacts does not repair the gap. It is no counterexample to the transfer.

By Theorem 3 we can buy all six thick heads together at the outset. This handles the entire example. A direct cover of size 31 uses $`21`$ owner payments, the six spokes and all four matching labels. Switch each thick owner to its thick leg and keep every other base.

## A connected extension with an arbitrarily large excess for keeping all bases

Attach $`r`$ modules with only $`a`$ shared. Each uses the following construction on six heads $`u_0=a,u_1,\ldots,u_5`$. For each unordered pair of indices make a fresh head $`v_{ij}=v_{ji}`$. Include the edges of the 30 owners

$$
u_i v_{ij} R_{ij}\qquad (i\ne j),
$$

using distinct new exterior tips for ordered pairs. For each $`i`$ put a five-cycle on the five tips $`R_{ij}`$ in increasing order of $`j\ne i`$. Include $`R_{ij}R_{ji}`$ in the matching for every $`i<j`$.

The head graph of a module is the subdivision of each edge of a complete graph on six vertices once, so it has girth six. Combining at a cut vertex preserves the girth bound. There is no exterior triangle. The ordinary contacts in row $`u_i`$ use its five-cycle. The matching contacts use the head $`v_{ij}`$ shared by two matched tips. There are no alternates in a module.

Again $`\nu(F)=\nu(F-M)=q=21+30r`$ by counting legs. In $`K`$ each module row has five legs and one spoke at its row head. Every ordinary contact uses two of these and each triangle on a base uses one. If a contact is used, at most five triangles in that row fit. Without a contact there are only five bases. Summing these upper bounds and the 21 from the original graph gives $`\nu(K)=q`$ even though the groups share $`xa`$.

All new row legs are thick. The component including $`a`$ remains cyclic after adding its new tips, so apply Theorem 3 there. The remaining ordinary contacts of the modules have no thin owners, giving isolated label vertices with one tag each. The matching contacts from modules are untagged, again with one isolated label each. In the original graph only the three matching contacts at $`DF,IJ,MN`$ remain after the thick switches. The endpoints of $`AC`$ give no additional contact to pay. Each remaining label there meets two thin owners, so its component is affordable. Thus all remaining weak gains are disjoint realizations with at most one tag each. The test succeeds.

On the other hand, any cover containing all $`q`$ bases must spend at least $`6\cdot3+15=33`$ additional payments in every module. A row's five ordinary contacts need at least three purchases even allowing labels. Different rows have disjoint contact edges, and each of the 15 matching contacts is edge-disjoint from them and from the others. Thus the excess over $`2q`$ is at least $`3r-21`$. This rules out keeping every base for large $`r`$. The activated hexagon remains, and all three two-tag gains persist in the ungrouped test. In particular the head-independence theorem does not apply.

Run the adjacent Python checker with Python 3.10 or later and assertions enabled. Its tests reconstruct the graphs and the contact patterns. The arguments above prove the general multiplicities and ranks.
