# Review of the eight-route threshold

26 December 2026 UTC. Independent agent-assisted open review of [Theorem 3](layers.md), SHA-256 prefix `62c39644b5f2`. **Pass.** Eight routes suffice without the cleanliness restriction. This uses distinct listed exceptional owners, disjoint families, global anchor uniqueness and exclusion from targets, and the original maximum packing. I checked sufficiency only. No Lean or Rocq check.

When an owner must move, discarding its requested legs leaves at most seven live edges, each blocking at most one route at this base. Only the new target needs protection. Earlier owners cannot reuse processed legs. A forbidden unused edge persists even if it is an anchor. Thus all preparation costs can be counted before routing against the original packing.

For a unit freeing one packed edge, at most one additional incident unused edge needs avoidance. For an incident pair in different units only one unit must avoid their shared edge, which contains their common vertex. Within one unit an already unused second edge can itself be the extra avoidance. In the mixed ordinary-page case the only possible extra side meets the required spoke and the other unit is separated. These situations never accumulate at one unit.

In a four-clique omit the common vertex. In a five-clique with packed faces $012,034$, symmetry reduces the packed edge to $01$ or $12$ and the extra edge to $13$. The replacements $034,124$ and $014,023$ use only $14,24$ and $14,23$ respectively as new edges. Two prescribed packed edges in one unit cost at most four by the number of unused edges. Independently enumerating maximum face sets and forbidden singletons or incident pairs gave 48 four-clique cases and 480 five-clique cases. The maximum new-edge counts were two with one packed prescription and three with two. For two units sharing an unused edge, the 196 labeled choices of old packings and incident packed prescriptions at a fixed endpoint all admitted disjoint replacements costing four in total.

I obtained these request bounds, including all listed legs.

| Other two positions | Maximum |
| --- | ---: |
| Listed legs or residual edges | 5 |
| One type 3 and a connector or listed leg | 7 or 6 |
| One ordinary-page owner and a connector or listed leg | 5 or 4 |
| Two ordinary-page owners | 5 |
| Ordinary-page owner and type 3 | 7 |
| Two type 3, at least one unmarked | 8 |

The first row frees an incident pair. A lone type 3 owner separates the changes at its three vertices. A lone ordinary-page owner can avoid the connector or its entire unit by the ordinary-page lemma. Two such owners can take distinct tips at meeting bases. At disjoint bases unavoidable collision would require all four cross edges unused, forcing a unit at a shared apex or contradicting a packed leg. In the mixed row, intersection at $v$ excludes both base vertices from units through $t$. At $b$, choosing $s\ne t$ leaves only $bs$ to avoid with $bt$, since $bf$ has unique common residual neighbor $t$ and $s\ne f$.

In the last row the first exclusion gives $t\ne v$. The changes through $i$ are separated from those at $x,f$. No unit contains both outer spokes, since then $xv$ supplies an extra common neighbor on $ix$. At least one outer spoke is unused, so at most three packed spokes need freeing. Thus one leg and four spokes cost at most $1+1+3\cdot2=8$. The case of two packed outer spokes requires no insertion.

I checked the cover inputs in the owner-covers folder, including Section 5 of `multiple.md`, and ran `bash multiple-check.sh` successfully. The existing argument buys the unique marked position at each one-mark owner and all uncut core positions. The surviving triangles therefore need at most the uncut listed legs counted by $h$, giving the stated expected change $-2s+h/2$. The strictness argument is unchanged. I used the earlier mixed cost estimate as an input.
