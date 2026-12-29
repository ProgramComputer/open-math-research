# Boolean infeasibility and a costly restriction to all bases

Extension to [the odd-cycle obstruction](six.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). Agent-assisted, 29 December 2026 UTC. [Independent review](review.md). No formal verification. The extra cycles use the same contact-cost device as [the separating family in the weight note](../../potential.md#4-a-family-separating-the-criteria).

Fix a graph $`D`$ with $`n>0`$ vertices and $`m`$ edges. In the construction of the odd-cycle obstruction, the initial common rank is $`q=6n+8m`$. For each pair of rows $`i,\bar i`$ add $`r`$ disjoint pairs of ordinary five-cycles, with $`r`$ a positive integer. The pair of cycles described below uses fresh exterior vertices and five new column heads $`p_t`$ for $`t\in\mathbb Z/5\mathbb Z`$. These new columns belong to $`U`$. Each pair is otherwise disjoint from the rest of the graph except for the row heads and $`x`$.

With exterior vertices $`L_t,L'_t`$, add all edges of the ten owners

$$
a_i p_t L_t,\qquad a_{\bar i} p_t L'_t.
$$

Add the ten cycle edges $`L_tL_{t+1},L'_tL'_{t+1}`$ and the five matching edges $`L_tL'_t`$ in $`M`$. There are no other new old-graph edges. Join $`x`$ to the new column heads as usual.

**Ranks and switches.** The only new triangles in $`F`$ are the ten owners, the ordinary contacts at the cycle edges on the respective rows, and the five contacts $`p_t L_t L'_t`$. In particular the prism on the exterior vertices has no triangle. Every new triangle uses exactly two of the twenty legs of the ten owners. Thus each pair adds at most ten to the packing number of $`F`$ and $`F-M`$, attained by the new owners. In $`F-M`$ each cycle contributes at most five, strictly less if any ordinary contact is used because a contact blocks two native tips. This preserves uniqueness of the maximum packing in $`F-M`$.

In $`K`$ there are also triangles through $`x`$ on the new bases. In either row of a given pair, if there are no ordinary contacts in the packing, its five bases allow at most five triangles from this cycle. If it takes $`s\ge 1`$ ordinary contacts, at most $`5-2s`$ native owners remain and at most one triangle through $`x`$ can use the row. Hence the contribution is at most $`s+5-2s+1\le 5`$. The upper bounds sum even if different pairs compete for a spoke. Thus all three ranks become

$$
q'=q+10nr.
$$

The active heads are unchanged, and the new owners are required. Their tips have no second owner. The old switch clauses therefore remain unchanged. For nonbipartite $`D`$ the switch test still fails.

**Cost with every base purchased.** With all bases in the cover only the contacts remain. Before adding cycles their exact cost is $`3n+2m`$, one per disjoint group at $`R_i,S_i`$ or $`Y,Z_Y`$. On each new five-cycle, a row leg meets two consecutive ordinary contacts, while a cycle edge meets only one. At least three purchases are necessary, and three alternating row legs suffice. The two cycles use disjoint edge sets in these contacts. The five new matching contacts are edge-disjoint from each other and from the ordinary contacts. Thus each pair needs exactly eleven more purchases, so the exact total is

$$
q'+3n+2m+11nr = 2q'+nr-3n-6m.
$$

Taking $`D`$ to be a triangle and $`r=10`$ gives six active rows, rank $`342`$ and minimum cost $`687`$ under this restriction, exceeding $`684`$. The excess grows without bound with $`r`$.

**Unrestricted cover.** Buy the old core's bases and labels, the $`2n`$ row spokes, and for each added pair all ten row legs and all five matching edges. The spokes cover the new triangles through $`x`$, the row legs cover the owners and the ordinary contacts, and the matching edges cover all remaining contacts. This costs $`q+3n+2m+2n+15nr\le 2q'`$. The amplification combines two obstructions on the same active rows. The new pieces have their own cover and packing bounds, so the example does not rule out a reduction that removes them before attempting the switch test.
