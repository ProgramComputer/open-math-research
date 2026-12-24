# Blind review of “A Ramsey saving in the fractional triangle packing bound”

24 December 2026. Independent agent-assisted review in fresh context. I read the anonymous manuscript, its four rendered pages, the supplied Lean sources and the relevant literature. I had no role in developing the argument. I reviewed the mathematical proof independently of the formalization.

**Verdict.** Theorem 1 and Corollary 4 are correct. Together with the cited examples, the argument determines the optimal order of the universal additive improvement in the fractional packing comparison. For $x=\nu^{\ast}(G)$ and $t=\tau(G)$ the saving $2x-t$ is $\Omega(\sqrt{x\log x})$ for all finite loopless multigraphs as $x$ grows. Some simple graphs attain this order. The statement concerns the order of the saving and leaves its best constant undetermined. The original integral conjecture $\tau(G)\le 2\nu(G)$ remains open. The Lean statement covers Theorem 1. The corollary and its applications rely on written arguments.

## Comparison with the sources

- [Krivelevich, Theorem 8, p. 284](https://www.math.tau.ac.il/~krivelev/2.pdf#page=4) bounds the integral cover by twice the fractional cover on simple graphs. Section 3 identifies the fractional optimum with $\nu^{\ast}$ by duality. The tightness comment is on p. 285. The reverse comparison between $\nu^{\ast}$ and the integral packing is Theorem 7.
- [Chapuy, DeVos, McDonald, Mohar and Scheide, v2, §2](https://arxiv.org/pdf/1012.0372v2#page=6) give $t\le 2x-\sqrt{x/6}+1$ in Theorem 2.3. Their comment after Lemma 2.2 explains why strengthening the independent-set estimate alone would not improve their bound. The graph on half-weight edges on p. 7 and the apex construction on pp. 8–9 are correctly credited. The order question here closes the gap between these two estimates.
- [Liu and Zeng, v1, §3, Case 1, equation (3), p. 6](https://arxiv.org/pdf/2610.15539v1#page=6) give the underlying cut comparison. The manuscript proves its discrete version directly. Its proof requires neither density nor optimality of the edge weights.
- The [1990 Tuza DOI](https://doi.org/10.1007/BF01787705) matches the bibliographic record. I could not retrieve the Springer abstract. I checked the exact conjecture in [Tuza’s own restatement, Example 1, p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2). The triangle hypergraph has the original edges as vertices, so a matching gives edge-disjoint triangles and a transversal gives a triangle edge cover. Tuza cites both earlier sources on p. 711.

## Mathematical checks

1. For $j<4N$, three weights at most $j$ cannot reach $12N$. Also $m_j\ge4N$ and $j+2m_j=12N-2+(j\bmod 2)$. The cut expectation counts copies separately without requiring independent crossing events. A missed triangle would contain a noncrossing edge of weight at most $j$, and both other weights would be at most $m_j$. This proves both inequalities in Lemma 2.
2. The sums in Lemma 3 count each index below $4N$ twice. The values of $m_j$ count each index from $4N$ through $6N-1$ twice. The high indices are the odd integers from $6N+1$ through $12N-1$, each used once. Thus the sum is at most $2W$ even for numerators above the denominator. The minimum exists since $N>0$. Minimization gives $9Nt+3N(A_i+A_{h_i})\le 2W$. Rewriting the left side as $12Nt+3N(A_i+A_{h_i}-t)$ verifies the coefficient in Lemma 3.
3. Two adjacent copies must have distinct intersecting endpoint pairs. Three such pairs across one cut must form a star, since the only other arrangement is a triangle. Its three distinct leaves would support a triangle of light copies. This proves triangle-freeness even with parallel copies. Restoring $I\setminus B_{h_i}$ excludes a missed triangle with zero, one, two or three restored edges by the light bound, $h_i+2i=12N-1$, independence and the cut respectively. Consequently $t+|I|\le A_i+A_{h_i}$. Lemma 3 gives $12Nt+3N|I|\le24\sum_e w(e)$. The factor of three cancels as claimed. This includes $t=0$ and the empty graph.
4. Both linear programs are feasible. In the form of [Goemans, Theorem 3.3, p. 4](https://math.mit.edu/~goemans/18433S13/polyhedral.pdf#page=4), including the packing nonnegativity constraints as rows gives the required dual cover inequalities. Upward rounding loses at most $|E|/d$ in cover weight. The lower bound on the independent set is uniform in $d$ by induced restriction, so the witnesses may vary in the limit.
5. The [Ramsey upper estimate recorded by Kim, equation (1)](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf#page=2) gives the claimed lower estimate for $a(b)$ by taking a small fixed constant in the inversion. Kim’s Theorem 1.1 supplies the opposite construction. Each base edge of the cone belongs to exactly one triangle, so replacement by a spoke is valid. The bounds $(n-\alpha(H))/2\le x\le n/2$ give $x\sim n/2$.
6. The bundle argument works for nonnegative integer costs. Splitting a triangle's weight uniformly gives each copy of a positive-cost edge its original load divided by the cost. A zero-capacity edge forces incident triangle weights to vanish. For an integral counterexample, $t\ge2k+1$ implies $\lceil t/2\rceil\ge k+1$ and hence $8(x-k)\ge a(k+1)+4$. Disjoint four-cliques show why this necessary condition alone does not settle Tuza’s conjecture.

## Formal scope

`Specification.lean` defines `RamseyCover.Claim` directly using endpoint maps on a finite set of copies. Looplessness forces the three witnessed vertices to be distinct, which also excludes repeated copies. The cover hypothesis ranges over every subset meeting all such triangles. The conclusion quantifies over one subset and one symmetric, irreflexive, triangle-free relation restricted to it, followed by **every** independent subset. The denominator, coefficients and direction of the bound match Theorem 1 exactly.

`Comparison.lean` declares `RamseyCover.verified : Claim` via `TriangleThreshold.arbitraryDenominator`. I traced the cut, threshold counts, cover inequalities, conflict geometry, restoration and rescaling in the supplied source. The arbitrary ambient types allow unused vertices or edge labels without changing the finite graph. I found no missing hypothesis or extra assumption. This was a source review. I did not rebuild Lean, audit an actual export or run the kernel checkers.

## Exposition and attribution

The introduction explains the obstacle and the role of the new cut. The proofs are readable without Lean. All four pages are legible. No substantive proof revision is needed. I recommend the following small edits.

- In §4 say “nonnegative integer edge costs” explicitly. Negative capacities would be infeasible. Cite Chapuy et al., pp. 3–4 for the bundle correspondence.
- Replace the unnecessary $t<x$ branch with $x\le t$ by fractional relaxation. Specify that the threshold indices are integers.
- The Tuza link currently targets a metadata endpoint. Link the DOI directly and consider adding the readable Example 1 above. Krivelevich’s [DOI](https://doi.org/10.1016/0012-365X(93)00228-W) can accompany the accessible scan.

The cited prior contributions are distinguished correctly. This review does not assess author credits withheld for anonymity or establish priority against all other literature.

## Editorial response after the review

We specified nonnegative costs and integer thresholds, cited the bundle argument and replaced the unnecessary case split by the inequality from relaxation. We added Krivelevich’s DOI and Tuza’s Example 1. The final manuscript starts Theorem 1 on page 2. DOI redirects at several publishers returned access errors during the automatic check. For those entries we kept the DOI in print and linked to the Crossref record or author text. The [sources](sources.md) include the direct DOI and the scope of the source checks. These changes leave the theorem and Lean files unchanged.
