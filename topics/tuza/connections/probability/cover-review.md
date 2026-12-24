# Independent review of the two cover arguments

24 December 2026. Agent-assisted review by a separate Codex agent. I reviewed the proposed argument with its attribution visible. This was a mathematical review of partial results, with no Lean or Rocq verification.

**Verdict.** Both cover theorems pass, including the vertex-cost version of the first. Taking the matching theorem in the companion README as an input gives both strict Tuza corollaries when at least one triangle is present. The general conjecture remains open. I found no counterexample or substantive gap. The tests give criteria genuinely outside the direct scope of several earlier sufficient conditions. The examples below distinguish their hypotheses. They do not establish historical priority.

The reviewed drafts, before the editorial revisions below, had SHA-256 digests `a8b58a0ee9dab7acac825b4c3dab92056e4add3cac24a13fddf0d7c618194b63` for `extension.md` and `4a5e46de5c40c36bda9712d49356f4c7395c4f477ea3bc90c6baabe8be2c6aba` for the matching `README.md`. I checked the matching statement, transfer and scalar test. This report does not serve as a separate full review of the proof of the matching theorem.

## Original claim and transfer

The [published abstract of Zsolt Tuza, A conjecture on triangles of graphs, Graphs and Combinatorics 6 (1990), 373–380](https://link.springer.com/article/10.1007/BF01787705) asks whether an upper bound $k$ on edge-disjoint triangles implies a cover by at most $2k$ graph edges. It cites the earlier Eger problem on p. 888. For finite simple graphs this is equivalent to $\tau\le 2\nu$ by setting $k=\nu$. Taking graph edges as hypergraph vertices and triangles as triples preserves both parameters exactly.

In each corollary require an **optimal fractional cover satisfying that cover test** and an **optimal fractional matching of incidence girth at least 540 on its positive support**. The latter is unrestricted in degree. In the first corollary the cover test separately restricts the incidence girth and degrees after paying entries at least $2/3$, erasing zeros and merging duplicates. Degree at most five is allowed, as is degree six with at most two triples. In the second corollary there is no cover girth condition. Keep the zero-weight graph edges in the packing support incidence graph when they belong to supported triangles. A deleted zero-weight coordinate in the cover proof can still represent a packing conflict.

For nonempty edges of rank at most three, pad each short matching constraint with fresh private vertices as in the companion README. These add only leaves, each of load at most one, and cannot change conflicts. An unweighted optimum has equal fractional objectives by LP duality. If there is at least one hyperedge, $\nu^{\ast}\gt 0$ and the matching estimate $\nu\ge(3/4+10^{-14})\nu^{\ast}$ gives $\tau\le1.5\nu^{\ast}\lt 2\nu$. If there are no hyperedges both parameters are zero. The first conclusion for full incidence girth at least 540 and maximum degree at most five follows since all reductions take subgraphs of the incidence graph, with one representative kept per merged constraint. The cost variant for covers does not itself extend this unweighted transfer.

## Clock argument

* Every surviving edge has two or three positive coordinates below $2/3$. The target bounds on the sums of $q$ follow by subtraction. A padding entry has $A=1$, $r=0$ and deterministic inclusion. No constraint can have all three initial flags set. Paid coordinates individually cost at most $1.5$ times their fractional cost. The residual guarantee is a coordinatewise probability bound, so linearity extends it to all nonnegative vertex costs.
* On $0\le B\le7/4$, the high-branch slope in $q$ is at least $1/40$. For each coordinate tested one can keep it fixed and increase the other coordinates to reach sum $3/2$, keeping any dummy fixed. The equations are symmetric in the three positions. Sorting after inflation is valid. For $B,D$ the box upper bounds also apply to the original triple, by monotonicity, so there is no reliance on an unproved continuation outside the certified domain.
* I inspected the integer code. The pruning retains all sorted triples on the plane. The initial mass and rate use the same upper $q$ before rounding. Although $r$ decreases on its upper branch, the combination $A+rB$ is monotone in $q$ throughout the domain. The separate bound on $r$ at the scalar test uses both endpoints and the switch. The trial width $3/64$ controls the entire step by a first-exit argument with positive denominators. Nonnegative increasing convex factors have convex product, giving the endpoint trapezoid bounds for $D$ and its powers. The stored last derivative may correspond to a coarser endpoint, which is safe. On the upper branch $1-A-rK=(1-q)(23-13K)/10$ with $K=\int D^5$, exactly the claimed slack. Even the sixth-power numerator is bounded by $729\cdot 2^{50}$ since upward rounded integer products are bounded by their corresponding integer powers of three in scaled units. The integrals and remaining arithmetic fit signed 64-bit integers.
* Degree at most five uses the arithmetic mean of fifth powers padded by ones. At degree six at least four incident pairs force $q\le1/2$. Hölder gives a mass bound $(1.5^2\cdot0.8^4)^{1/6}=0.9864848\ldots\lt 0.99$, with pointwise bound twelve. There is enough unused mass for the extra interval. An initial flag and later arrival are mutually exclusive outcomes of the same per-vertex random choice.
* In the tree process a parent vertex arriving at a positive time has been absent up to then. Its incident constraint cannot have blocked either child, so the two child branches can be computed with that constraint removed. The proposed probabilities are at most one by the integral estimate. Their equations match the actual recursion including the initial flags. There are at most ten real child entries per vertex, hence a difference bound with coefficient $12\cdot10=120$. Iteration gives uniqueness. The late allowance is at least $1/3-2\cdot10^{-5}\gt 1/4$ per constraint. This yields a bonus of at least $2.44140625\cdot10^{-9}(1-q)$.
* A decreasing chain of 128 continuous arrivals is simple and has 127 transitions. The common envelope has integral at most $1+\log(12)+10^{-5}\lt 3.5$. The root bound follows from $1.3\cdot3^6+10^{-5}\lt 1000$. The tail coefficient $1000\cdot35^{127}/127!$ is less than $4.147\cdot10^{-15}$. The same factorial bound for variable length excludes infinite paths in the tree. The first 128 vertices are within 254 incidence steps, inside the coupled radius 260 ball. A first discrepancy would have to propagate across that ball by earlier positive arrivals. Flags need no recursive calls. The late bonus dominates the error even as $q$ tends to one.

## Cut argument

Each unpaid triangle has at most one zero edge. Two nonzero unpaid edges paired with a zero have $p_i+p_j\le1$. Three pairwise incident graph edges form a triangle or a star. In the first case the third edge of each pair is positive. In the second case the three outer edges would be a zero-weight triangle. This proves that $J$ is triangle-free.

The common threshold gives $\mathbb E r_i=p_i$, probability $2h_i$ of a half, and joint probability $2\min(h_i,h_j)$ of two halves. A one cannot be adjacent to a half or another one. Every retained positive edge crosses a common cut. This excludes all-positive triangles, and independence in $J$ excludes the remaining unpaid triangles.

I checked the finite potential recurrence and discrete convexity exactly, including the truncation at degrees eight and nine. The loss summed over all center deletions uses $\sum_{u\sim v}(d_u-1)$ because the lack of triangles guarantees each relevant center leaves $v$ present. Combining the two orientations of an edge gives the stated nonnegative product of differences. This proves the claimed weaker [Shearer estimate](https://doi.org/10.1016/0095-8956%2891%2990080-4) directly.

Given the colors of the two endpoints of a crossing edge, each adjacent pair in $J$ uses a distinct third vertex, since a triangle containing this edge can have only one other positive edge when it has a zero. Thus the degree distribution is binomial, with no need for global independence. The exact values $g(3)=101/200$ and $g(4)=11/25$ yield the integer supporting line $7/10-13d/200$. The expected degree sum is $4\sum_{ij}\min(h_i,h_j)$ and the expected order is $2\sum_i h_i$. The hypothesis gives the required factor $40/13$, including when both sides vanish. The contribution from a half is at least one quarter in aggregate, and a one survives with probability one half. Finally $1-p_i/2=1.5y_i$ on the unpaid positive edges.

## Independent reproduction

I used Apple Clang 21.0.0, C++17 and Python 3. The separately written checker [indep.cpp](indep.cpp) partitions the first two sorted coordinates by squares and recovers the third from the sum plane. It uses scale $2^{38}$, 96 time steps, signed 128-bit arithmetic, unrounded affine coefficients at the upper endpoint, a single division for the reciprocal bound and successive multiplication for powers. Thus its domain subdivision and arithmetic differ from the draft's cube check. The two checks use the same convexity argument. The file [recalc.py](recalc.py) checks the tail, mass and degree constants with rational arithmetic.

Run these commands from this folder, with assertions enabled.

```sh
c++ -O3 -std=c++17 cover.cpp -o cover
./cover
c++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=undefined -Wall -Wextra -pedantic cover.cpp -o cover_sanitized
./cover_sanitized
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined indep.cpp -o indep
./indep
python3 recalc.py
python3 verify.py
```

Both runs of the extracted [draft checker](cover.cpp) gave `21031 10 1581910`. The independent test gave `8148 rectangles, depth 10`. Neither sanitizer run reported errors. The rational test printed `Exact scalar checks passed.` The matching checker reported tangent constants near 0.140925 and 0.167246, a successful clock check and a tail of approximately $2.0254\cdot10^{-22}$.

## Scope against prior criteria

[Vamshi Jandhyala, Hexagon 2612.03499v1, Theorems 1.1, 1.4, 1.5 and 4.4](https://hexagonmath.org/pdf/2612.03499v1#page=10) treats independent vertex sets meeting every triangle and a more general exact-one marking with an ordinary auxiliary graph. The [author's version record](https://vamshij.com/research/tuza-independent-transversal/) says the paper was unchanged in [the second archive](https://doi.org/10.5281/zenodo.25337911). An independent hitting set supplies an exact-one marking by marking the edges outside it. A copy of $K_5$ forbids every such marking, since its ten triangles would require three times the number of marked clique edges to be ten. This obstruction is also stated in Jandhyala's §7. The two constructions below use this distinction.

**Cut criterion beyond the clock criterion.** For $n\ge410$ put $N=\binom n2$ and start with $K_n$. For each edge make that edge one spoke of a wheel of rim length 271, taking fresh vertices otherwise. No triangle mixes different wheels except the triangles already in the clique. Put $y=1/2$ on spokes and zero on rims, $x=1/2$ on wheel triangles and zero on clique triangles. Every spoke is saturated and both objectives equal $271N/2$. The private rim edges have load $1/2$, so every optimal cover puts zero on them. Tightness around each odd wheel forces all spoke weights to be $1/2$. Thus $J$ is a disjoint union of 271-cycles, and packing incidence girth is 542. The cover residual retains the clique triangles, violating the clock test. The private rims preclude a fractional triangle decomposition, as each would require its unique triangle to have unit weight.

The active edge and triangle counts are $m=542N$ and $T=(271+(n-2)/3)N$. Every packing has at most 135 triangles per wheel and at most $N/3$ clique triangles. Hence $\nu\lt m/4$, $\nu\lt T/3$ and $m\lt 2T$. This separates the cut test from all three numerical thresholds in [Chen, Diao, Hu and Tang, arXiv:1605.01816v3, abstract](https://arxiv.org/pdf/1605.01816v3#page=1). It does not exclude simpler arguments for the examples themselves.

**Clock criterion beyond the cut criterion.** Start with a finite connected bipartite 4-regular graph $B$ of girth at least 270. Such a graph follows by using four involutions in the finite colored-tree construction in the matching README and taking a connected component of the bipartite double cover if needed. The four colors give perfect matchings. Subdivide one edge of one matching, obtaining $F$. That edge lay on a cycle since an even-regular graph has no bridges. Thus $F$ is connected, has an odd cycle, retains girth at least 270 and has average degree above $40/13$.

Cone over $F$ with hub $a$. On the triangles use $x=1/2$ for matching edges including both subdivided segments and $1/6$ for the other edges. Every spoke has load one. Set $y=1/2$ on spokes and zero on the base. Add a $K_5$ sharing only $a$ with the cone. Attach two triangles with separate fresh tips to each clique edge. Give each such triangle $x=1/2$, and pay $y=1$ on each clique edge. Join one other clique vertex $b$ to one base vertex $u$ by an edge $bu$. All unspecified entries are zero. The added triangle $abu$ is covered by $ab$ and makes the two triangle systems connected by edge sharing.

The total objectives agree. Every optimum cover has the specified entries since slack loads force zeros, tight private triangles force the paid clique edges, and tight cone triangles around an odd cycle and connectivity force the spoke values. The residual is the pair graph $F$, of maximum degree four. Both incidence girths are at least 540, the private supported triangles adding only tree components. But $J=F$ with $h_i=1/2$ throughout, so the cut density test fails.

These witnesses show that the two direct criteria are incomparable, even with a choice of optimal cover. Neither requires Jandhyala's marking. Both witnesses admit special reductions. The comparison does not show that any specific witness had an unsettled Tuza inequality, or that the bounded-degree high-girth corollary alone is outside every previous method. The first proof also gives a weighted cover result on arbitrary rank-at-most-three hypergraphs, beyond the type of graph conclusion treated by Jandhyala.

On 24 December 2026 I searched for `Jandhyala Tuza conjecture triangles packing covering bounded degree linear hypergraphs girth`, `"Tuza" "girth" "hypergraph" "Berge" packing triangle Aharoni Zerbib 2026 rank degree`, `"Triangle Packings and Transversals" "K4" few triangles maximum degree 5 conjecture`, `site:x.com Tuza "triangle" high girth hypergraph degree five matchings`, and `site:github.com "Tuza" "girth" triangle packing "fractional" residual degree`. These were bounded web-index searches. I found no matching theorem covering the whole proposed regime. GitHub and X indexing is incomplete. No priority claim follows.

## Suggested wording

Specify at least one hyperedge wherever a strict inequality is stated. Use “optimal fractional packing” throughout, since an integral optimum always has acyclic incidence support. For the first theorem call the cover a minimum-cost bound when vertex costs are present. For the second, write the final identity $1-p_i/2=1.5y_i$ explicitly. These are clarifications. I found no mathematical repair needed.

## Editorial follow-up

The [revised cover arguments](extension.md) include the suggested wording. The original checker was extracted verbatim into [cover.cpp](cover.cpp). See also the [matching theorem](README.md) and its [independent blind review](blind-review.md).
