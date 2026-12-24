# Independent blind review of the two-star packing condition

Agent-assisted review, 24 December 2026. I reviewed anonymized copies of `TuzaGraph.lean`, `StarQuestion.lean`, `StarExchange.lean` and `StarFinish.lean`. I had no role in developing the argument and received no prior verdict.

**Verdict.** The proof establishes the stated necessary condition for every ordered triangle in an edge-minimal counterexample. I found no mathematical or formal gap in that result. Tuza’s general conjecture remains open in this argument. It would still be necessary to rule out graphs satisfying the condition or obtain a contradiction by other means.

## Source and definitions

I checked the [published abstract](https://link.springer.com/article/10.1007/BF01787705#Abs1) of Zsolt Tuza, [*A conjecture on triangles of graphs*](https://doi.org/10.1007/BF01787705), *Graphs and Combinatorics* **6** (1990), 373–380. Tuza asks whether an upper bound $k$ on the number of pairwise edge-disjoint triangles implies a triangle edge cover of size at most $2k$. Taking $k=\nu(G)$ gives $\tau(G)\le 2\nu(G)$. Conversely this inequality implies Tuza’s formulation for every $k\ge\nu(G)$.

In `TuzaGraph`, each edge of a simple graph is an unordered two-element set. A triangle consists of the three edges on three distinct vertices. `Cover` requires a subset of the graph’s edges meeting every triangle. `Packing` requires pairwise edge-disjoint triangles and permits shared vertices. `Opt` compares cardinalities against every packing. These definitions agree with the finite simple graph question. A finite edge set suffices even if the ambient vertex type has extra isolated vertices.

The witnesses in `Holds` give $\tau(G)\le |C|\le 2|P|\le 2\nu(G)$. In the reverse direction, extremal witnesses exist by finiteness. This equivalence is my interpretation of the definitions. Lean uses the witness form directly. Crucially, `MinimalFailure` requires the inequality for **every proper edge subset**. The argument uses a deletion of two edges. A hypothesis about single-edge deletions alone would need separate justification.

## Independent reconstruction

1. Delete two distinct edges $a,b$. Minimality supplies a packing $P$ and a cover $C$ in the smaller graph with $|C|\le 2|P|$. Restoring $a,b$ to the cover meets every triangle of $G$ and costs at most two more edges. Any packing of $G$ larger than $P$ would then witness the inequality in $G$, a contradiction. Thus $P$ is maximum in $G$ and avoids both edges.
2. Fix any triangle $uvx$ and write $H=G-uv$. Apply step 1 to the pairs $uv,vx$ and $uv,ux$. Both resulting packings lie in $H$ and are maximum in $G$, so $\nu(H)=\nu(G)$. Every maximum packing in $H$ must use at least one of $ux,vx$. Otherwise one could add $uvx$ in $G$. Hence the two witnesses realize the two opposite single-edge choices.
3. Let $P$ be any maximum packing in $H$ using $ux$ and omitting $vx$. Let $Q$ be any maximum packing in $H$ omitting $ux$. Step 2 forces $Q$ to use $vx$. Each packing uses an even number of edges at each vertex because each packed triangle contributes zero or two and the contributions are disjoint. At each of $u,v$ the symmetric difference of the two incident edge sets is therefore even. It is nonempty at $u$ because of $ux$, and at $v$ because of $vx$. Each difference has size at least two.
4. In a simple graph only $uv$ can be incident to both $u$ and $v$. That edge is absent from $H$. The two differences are disjoint, giving at least four distinct edges whose use changes.

## Formal scope and checks

I rebuilt the four files in the order listed above with Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) using the supplied compiled mathlib dependencies. Each invocation of `lean -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean"` succeeded. I then imported `StarFinish` afresh and inspected `#print Tuza.TwoStarClaim` and `#check Tuza.star_resolution`.

The theorem has type `Tuza.TwoStarClaim`. The specification quantifies over all ordered triples of distinct vertices spanning a triangle. Its last clause quantifies over **all** qualifying pairs of maximum packings. It requires only that the second packing omit $ux$. The proof derives its use of $vx$. The definition `Changed` counts the symmetric difference of edge sets in the union of the two stars. The lemma `separated` justifies adding the two individual counts. The bound concerns edge-use indicators, with no assertion about the number of triangles that change or the existence of an exchange path.

For each of `Tuza.avoidTwo`, `Tuza.twoStarObstruction` and `Tuza.star_resolution`, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. I found no extra graph assumptions or proof placeholders. This review used Lean’s kernel and the supplied dependencies. It did not include an independent kernel replay or a review of a separate manuscript.
