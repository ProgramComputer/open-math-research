# Independent blind review of the matching insertion argument

24 December 2026. Anonymous agent-assisted mathematical and exposition review.

**Verdict.** I found no mathematical gap in the matching theorem or the stated extension to an added edge set with bounded page incidences. Each gives a partial result on Tuza's conjecture. The argument leaves the unrestricted conjecture and the equality characterization open. There is no Lean or Rocq proof in the review materials.

I reviewed the anonymized argument and [Python checker](check.py) without earlier verdicts. The SHA-256 digests of the copies I read were

- `argument.md` — `5d6b222baf56e063fc1b9574478bd620bd0a4fbb5c55c804facb964c9dcc0fb1`
- `check.py` — `f19fdfbcc041e106d1f088526d3471cc9b31cd87f39e2a0c646b068184ba1d25`

## Scope and original statement

I checked [Z. Tuza, *A conjecture on triangles of graphs*, Graphs and Combinatorics 6 (1990), 373–380, abstract](https://doi.org/10.1007/BF01787705). For finite simple graphs, taking $k=\nu(G)$ gives exactly the proposed inequality. Conversely, if $\nu(G)\le k$, the inequality supplies a cover of at most $2k$ edges. The packing and cover both use graph edges, so sharing vertices is allowed.

In the extension, every triangle uses at most one edge of $M$. The graph $H=G-M$ has no induced diamond. Each old edge occurs in at most two new triangles, and each maximal clique of $H$ of order $n\ge2$ has at most $n$ incidences of its edges with new triangles. All three conditions on triangles and incidences are used.

The extension genuinely enlarges the class. Take two books of four triangles each. Their base edges share one endpoint and the books are otherwise vertex-disjoint, with no other edges. Removing both bases leaves two copies of $K_{2,4}$ sharing one vertex, with one incidence per old edge. If a matching leaves either base in place, it removes at most two spokes of that book. Two intact pages induce a diamond, since their tips are nonadjacent. Thus a matching would have to remove both bases, which is impossible.

## Reconstruction of the proof

**Decomposition.** The common neighbors of the endpoints of an edge in $H$ form a clique, since a nonadjacent pair would complete an induced diamond. Together with the edge this gives its unique maximal clique. An outside vertex adjacent to two clique members would lie in the same clique by uniqueness. Each page therefore uses two different blocks and a given base contributes at most one page to any one block. In the matching case each vertex starts at most one directed spoke per block, so the incidence bounds follow by counting starts in the block and at the two ends of an edge. The integer formulas follow by first fixing the packed pages or the old part of a cover. All old triangles lie in unique blocks and an uncovered page then forces exactly its own base. The binary encoding agrees with the [graphic incidence representation of Nomoto and van der Pol, §2](https://doi.org/10.1137/22M1511229). No cographic theorem is needed.

**Local choices.** I checked the rules before erasing any pages. Subsequent erasure can only reduce the spokes a packing must avoid. In orders two and three the only retained old triangle has one page incidence on each edge before erasure. In order four, two disjoint edges cover all faces. Up to three active edges, taking an active opposite pair when available, or removing one active edge with its opposite, leaves at most two adjacent edges. The four-edge supports are the cycle and the triangle with pendant edge. In the latter case the indicated deletion leaves two adjacent edges. In the cycle each active edge has exactly one incidence. Choosing at most one edge from each opposite pair leaves a face disjoint from all chosen spokes. The cover costs for zero, one and two requested pairs are $2,2,4$, respectively, each at most the original budget plus the number of requests.

For order five the cut average is $3m/5$. A constant cut of size three for every two-vertex side would force all pairs of degrees to have opposite parity. The selected split leaves at most two crossing active edges. Their endpoints miss a vertex, and each forbidden edge rules out just one of the three perfect matchings on the other four vertices. For order six a split with at most three active crossings exists by averaging. Six internal edges and at most two crossings fit the budget. The four displayed triples use twelve distinct edges, so their leave can be relabelled to contain any prescribed edge.

For $n\ge7$ I checked the [maximum packing constructions in §4.2, Notes 4.2.A–C and Theorem 4.2.A](https://faculty.etsu.edu/gardnerr/Design-Theory/notes-Design-Theory-LR2/Design-Theory-LR2-4-2.pdf). They apply to complete graphs of the required orders and use unordered triples with no repeated pair. In residue order $0,1,2,3,4,5$ modulo six the leaves have sizes $n/2,0,n/2,0,(n+2)/2,4$. Only existence is needed. For $n\ge10$, let $L$ denote the leave size. The budget left after covering within each part is

$$
\left\lfloor n^2/4\right\rfloor-\frac{\binom n2+2L}{3}
\ \ge\ \frac{n^2-2n-11}{12}\ \ge\ \frac{n+1}{2}.
$$

Here $2L\le n+2$ and $n^2-8n-17\ge0$. For $n=7,8,9$ I get $5,4,8$. The crossing probability of one edge is $\lfloor n^2/4\rfloor/\binom n2$, so the floor of the upper bound for the average crossing count is $\lceil n/2\rceil$. Thus all active crossings can be bought.

**Lifting and linearity.** A matching in $D$ specifies compatible spokes. Each block supplies the promised old packing after these spokes are known. For a transversal, actual edges are paid for individually and each compressed block obeys its joint bound. Fixed cover edges account for every erased page. These are separate constructions, so there is no requirement to avoid the cover when packing.

The only points of degree greater than two in $D$ are bases. Retained old triples are disjoint and each meets a page at most once. Two pages on one base cannot meet again by the one-page-per-block property. For different bases, two actual shared edges would determine the same graph triangle. A shared compressed pair puts two distinct tips in one block. Sharing a second compressed pair would put them in a second block. Sharing the other spoke as an actual edge would make that edge the edge of the two tips in the first block, contradicting the use of two blocks. Thus $D$ is linear, even for nonmatching $M$.

**Isolated triangles in the ordinary intersection graph.** At most one vertex of such a component is an old triple. With two pages touching that triple, their bases must differ. With three pages at least one base occurs only once. Any other page on that chosen base would also be ordinary and adjacent in the component, so the base is private. The two neighbors use different spoke points, each already of degree two. Hence the chosen page blocks no triple outside its component. One such page can be packed per component and two points suffice for its cover. This verifies the extra step required before using the [single-spine counting argument](https://github.com/1337isnot1337/solved-conjectures/blob/fffcc2be9085aaeda46c08f44d9e32e452affa92/results/tuza-single-spine-triangles/PROOF.md).

**Weighted lemma.** The remaining graph $Y$ is finite, simple and subcubic, with no component isomorphic to $K_3$. The [Tutte–Berge formula and Tutte's theorem, §9.3](https://iuuk.mff.cuni.cz/~ipenev/KGLectureNotes.pdf#page=156) apply to $Y$ and the even graph $J-v$, respectively. The deficiency of $J-v$ is even, so failure of a perfect matching gives at least $|U|+2$ odd components after deleting $U$. This replaces one odd component with at least $|U|+2$ while increasing the deleting set by $|U|+1$, contradicting the choice of $A$. For an even component the probability of selecting a vertex of internal degree $k$ is $1/(1+k)$ and its weight is at least $1+k/3$.

A nonsingleton factor-critical component has minimum degree two, since deleting the neighbor of a leaf would leave it isolated. For orders three and five the proposed choices have weights at least $2$ and $10/3$. For order seven a clique of four degree-three vertices would be a separate component. With at most two degree-three vertices the complement has at least thirteen edges, exceeding the Mantel bound of twelve. For connected subcubic components of order at least nine, complete graphs are impossible and odd cycles admit three colors directly. [Brooks' theorem](https://www.cambridge.org/core/books/abs/topics-in-chromatic-graph-theory/brookss-theorem/854C6C31329CA1F88FA91417A1F645BC) handles the remaining case. The largest color weight is at least $5d/9$, as required. The independent sets combine across components of $Y-A$ and Tutte–Berge gives precisely $r-s$.

**Final count.** The $d_Y(v)$ ordinary neighbors occupy distinct saturated points of the packed triple indexed by $v$. Thus the capacity left for blocking unrepresented pages is at most $3-d_Y(v)$. Each added page blocks at most two such pages, one through each spoke. Maximality gives $3u\le B+2a$. If $h$ isolated triangle components were removed, the total cover cost in $D$ is at most

$$
2h+r-s+a+u\ \le\ 2h+2|I|+5a/3\ \le\ 2(h+|I|+a).
$$

The right side is twice the size of the constructed packing. The lifting inequalities therefore give $\tau(G)\le2\nu(G)$.

## Computation and readability

I ran `python3 check.py` with Python 3.13.5 and assertions enabled. It exited successfully. The support counts were $8,57,638,9949$, with three exceptional labelled four-cycles. The budget test ran through $10{,}000$. The six-vertex matching counts were $14{,}796$, $8{,}829$, $5{,}277$ and $3{,}175$. The obstruction gave $(4,4)$ and the five-vertex nonmatching count was $8{,}577$. The checker branches correctly on omitting or taking a triangle for packing and on each possible covering edge of the first triangle. The obstruction's four pages are edge-disjoint and its four cycle edges cover all triangles. The reported pair is printed by the script, so I compared it manually.

I independently enumerated labelled graphs by edge masks on five and six vertices, then all nonmatching submasks $M$. I tested the incidence conditions using the union of the old triangles through each edge together with the edge itself to recover its unique block. For packing I maximized over the first packed triangle and deleted its edges recursively. For covering I minimized over deletions of one edge from a fixed triangle. I found $8{,}577$ and $986{,}785$ eligible nonmatching pairs, respectively, and no counterexample. These checks are supporting evidence only.

The proof is readable. I recommend specifying that all block decisions use the initial active sets and that page erasure follows those decisions. Make the private-base argument explicit and mention the odd-cycle case of Brooks' theorem. Cite the constructions in the packing notes because the summary there uses “maximal” ambiguously. In the comparison with [the TUZA-1–26 synthesis, §2](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md), attribute the combined equality claim specifically to restoration over the classified residual. The one-triangle restoration statement over a tripartite triangle hypergraph gives the inequality. These are expository clarifications. I found no need for a change in the mathematical hypotheses or conclusion. I make no independent priority claim.

## Editorial follow-up

The [revised argument](README.md) incorporates the recommendations above. The digest identifies the anonymous draft before editing. For the Mantel bound used at order seven, if a triangle-free graph has $m\gt 0$ edges on $n$ vertices, each edge has endpoint degree sum at most $n$. Summing and applying Cauchy–Schwarz gives $4m^2/n\le\sum_v d_v^2\le nm$, so $m\le n^2/4$.

An editorial [reconstruction of the nonmatching enumeration](nonmatching.py) reproduces both counts. Run `python3 nonmatching.py` with Python 3.10 or newer and assertions enabled.
