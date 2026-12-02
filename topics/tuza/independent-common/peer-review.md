# Independent review of the partial-spoke obstruction

**Verdict: accepted.** The stated obstruction covers arbitrary nonempty subsets of the two endpoint stars, arbitrary local triangle packings and covers, and nonlocal packings in every finite induced completion of maximum degree eleven. No substantive gap was found. The conclusion concerns this certificate method, not Tuza's inequality or existence of a minimal counterexample.

This was an independent agent-assisted, non-blind review on 2 December 2026. The reviewer did not produce the obstruction. The [independent direct optimizer](direct-review.py) imports no producer code. **Lean/Rocq coverage: none.** Priority and the literature search were not reviewed.

## Original definition and arbitrary partial marked sets

I checked the hypotheses against Puleo's edge-reducibility definition: [arXiv:1308.2211v3](https://arxiv.org/pdf/1308.2211v3), Definition 4.2, printed page 9; [version of record](https://doi.org/10.1016/j.ejc.2015.03.006). The marked set need not be disjoint from the selected cover.

There is a useful direct formulation that avoids the producer's cover normalization. Let $A$ be all edges incident to the marked endpoints. For each nonempty triangle packing $S$, put $P=E(S)\cap A$ and force $E(S)\setminus A$ into the cover. Minimize the cover size subject to meeting every triangle that uses $P$.

This loses no putative certificate with a nonempty marked set $F\subseteq A$. If a packed spoke lies outside $F$, the spent-edge condition forces it into the cover, so every triangle using that spoke is automatically covered. The original cover therefore meets every triangle using $P$. Conversely, any solution of this direct formulation with nonpositive defect gives a certificate by marking $P$. Every local triangle contains an endpoint, so $P$ is nonempty. A packing of size zero cannot yield a valid budget, because every allowed marked spoke lies in a triangle. These facts establish the required equivalence for excluding all partial marked sets.

## Independent finite optimization

The new [C++ implementation](direct-review.cpp) enumerates every edge-disjoint subset of the graph's 36 triangles. For each packing it forces its packed nonspokes into the cover, then solves the remaining triangle-edge hitting-set problem exactly over all graph edges. It does not use the producer's side matching states, spoke-mask recurrence, or restriction to normalized covers.

All **245,064 nonempty triangle packings** were checked. Independently counted side matchings give the same total: $364^2-1+204^2+158^2+145^2+158^2=245,064$. The exact hitting-set computation used 3,646,805 cached subproblems. In all four cases, classified by a packed $uvc$ triangle and selection of $uv$, the minimum defect is **one**. Explicit minimizing packings and covers were reconstructed and checked directly. This independently confirms the stronger finite obstruction.

The driver also reconstructs the graph from the rooted link, decodes and checks its graph6 identifier, verifies both endpoint links, all graph parameters and independent maximum-codegree common neighborhoods, and independently recovers the seven active zero states. The [result record](direct-review-results.json) contains witnesses, hashes and scope. Run `python3 topics/tuza/independent-common/direct-review.py` from the repository root; Python 3 and a C++17 compiler suffice. The recorded run took approximately 5.2 seconds.

## Induced completions and nonlocal packings

The completion argument is valid. Both endpoints already have eleven neighbors in the induced graph. Under the ambient degree bound they have no additional neighbor, so every triangle on an allowed marked spoke remains inside $J$.

A packed triangle not wholly inside $J$ contains neither marked endpoint and hence no allowed marked edge. All three of its edges must therefore be selected. Because $J$ is induced, such a triangle has at most one edge in $J$. Removing the triangle and deleting its selected edges outside $J$ removes at least two cover edges, preserves every marked-spoke cover obligation, and preserves all remaining spent-edge requirements. Edge-disjointness makes these deletions valid when repeated. The budget remains valid after each removal. Restricting the resulting cover to $J$ then produces the forbidden local certificate.

Inducedness is essential to this proof: adding edges among the existing private vertices can create triangles with two existing side edges, for which this deletion would remove only one new selected edge per packed triangle. Such additions are correctly excluded from the claimed completion theorem. The graph's reductions on other marked edge sets and the unresolved ambient compatibility question are also correctly separated from the proved obstruction.
