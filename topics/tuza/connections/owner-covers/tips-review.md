# Review of the extension to packed page sides

26 December 2026 UTC. Independent agent-assisted mathematical review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [the draft](many-tips.md) with SHA-256 prefix `2370c9459a51` against [the unit lemma](../packing-units/units.md), [the page lemma](../packing-units/path.md), [the two-page proof](multiple.md) and [the type 3 construction](all-type-three.md). This review was not blind.

**Verdict.** Theorem 1, the extension lemma, the nine-component bound and its applications, and Corollary 4 pass. The result gives $\tau(G)\le 2k+m-1$ for a nonempty eligible family in a fixed maximum packing of size $k$, where $m$ counts the other exceptional owners. This is a partial result. The general conjecture remains open. There is no Lean or Rocq verification.

## Extending one exchange

I used the original residual graph throughout. Every originally packed prescription belongs to exactly one unit. Only that unit needs to change for this edge. An originally unused prescription must count separately even if it lies in several units. An unchanged unit cannot supply a conflict since different units overlap only on originally unused edges.

A rooted source contains tips from at most one component. Removing that component rules out using an occupied side or changing an earlier unit twice. A clique source through $b$ sharing an edge with a new unit through $c$ would put $b,s$ in opposite private parts unless the source contained $s$. This contradicts $bs\in R$. A single edge through $b$ cannot lie in a unit through $c$ at all. For an unrooted clique, an outside endpoint sharing a unit with an edge of that clique has exactly the two edge endpoints as neighbors in the clique. The triangle determines the unit. With one representative per component, this costs at most one representative per endpoint.

At $b$, a rooted source can occupy at most two originally unused incident edges. For a fixed first conflict $bq$, two distinct candidate units intersecting in $bq$ cannot also have conflicts $bu,bu'$ from the same second source with $u,u'\ne q$. Equality would give a shared triangle. Otherwise $uu'$ joins private parts. This proves the charge of two per source pair. If the two sources share $b$ and another vertex, distinct conflicts would likewise force an edge between private parts or a shared triangle. A single-edge source fixes its conflict uniquely. These give the exceptional charges $7$ and $6$ when three sources concentrate at one endpoint. In all other cases of Corollary 3 the charge is at most $8$.

When both new units meet in $st$, the other endpoint $t$ is itself a tip in the chosen component. Hence a rooted conflict $bq$ misses both $s,t$. A four-clique cannot have the disjoint unused edges $st,bq$. In a five-clique the two triangles with the remaining vertex as center and opposite edges $bt,sq$ avoid all three forbidden edges. Only one unit must avoid $st$.

## Exchanges and cover

* In a pair involving a type 3 owner the three prescriptions pass through different vertices of that owner. Its unique common neighbor on each position separates the units. With two legs, choose the first page avoiding the connector and its changed unit. For a flexible first page there are at most two further forbidden tips, the next base endpoints. An ordinary first page supplies two single-edge sources even if its tip is a base endpoint.
* In the one-leg triple the two distinct tips see $i$. The changes through $i$ are separated from those through $x,f$. A unit containing both opposite spokes would give a second common neighbor on $ix$. Thus if either spoke is unused the changes work together. Only the source of $fv$ can meet $d,w$.
* In the two-leg triple the pair exclusions give $cx,bf,ag$ absent. The ordinary choice at $B$ avoids the unit through $x$ by absence of $xg$ for base $cg$, or uniqueness on $bx$ for base $bg$. For either choice at $B$, at most one source contains $a$, at most two contain $c$, and at most two contain $f$. The last count uses the fact that the source through $b$ or $c$ at $B$ misses $f$.

These arguments give the same pair exclusion, marking and two-leg exclusion as before. The [cover step](multiple.md#5-the-cover) uses only those conclusions and the common vertex cut. Its strict saving and [both refinements](free-gain.md) transfer without coordinating the temporary exchanges. I used the previously reviewed type 3 budget as an input.

## Remaining owners and local checks

Choose every eligible owner. A violation requires at least two others, including when no owner qualifies, by the one-owner cover. Each remaining type 2 owner has at most eight tip components. Every tip edge is unused because it belongs to distinct units through the two base endpoints. A tip with a packed side has degree at most one, since two neighbors would create an unused triangle. With no ordinary tip there are at most $8\cdot2=16$ tips. With one ordinary tip, every path from it stops after one edge, leaving at most $7\cdot2=14$ tips outside its star.

As a cross-check I enumerated all single faces of a labeled four-clique and all unordered pairs of edge-disjoint faces of a labeled five-clique, obtaining 4 and 15 packings. Over all ordered old and new packings and vertices I checked the two-edge source bound in 64 and 1,125 cases. Over all old packings and ordered distinct $b,s,t,q$ with $bs$ packed and $st,bq$ unused, the four-clique gave zero cases and the indicated five-clique replacement worked in all 120. These checks concern local packing options only.
