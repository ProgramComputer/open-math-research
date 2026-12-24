# Two cover tests for the fractional matching bound

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Reviewed cover theorems.** The [independent agent-assisted review](cover-review.md) includes examples distinguishing the two tests. The strict inequalities also use the [fractional matching theorem](README.md). Lean and Rocq coverage is ⬜ None. No priority claim.

## Independent-set clocks for the cover

Let $H$ be a finite hypergraph with nonempty edges of size at most three. A fractional vertex cover assigns $y_v\ge0$ with $\sum_{v\in e}y_v\ge1$ on every edge. Make the following reduction.

* Pay every vertex of weight at least $2/3$ and drop every edge it meets.
* Remove zero-weight vertices from each remaining edge. Merge any identical residual edges.

All surviving constraints have size two or three by feasibility. Suppose their incidence graph has girth at least 540, and every remaining vertex satisfies one of these conditions.

1. It belongs to at most five constraints.
2. It belongs to six constraints, at most two of which have size three.

Then $H$ has a vertex cover of size at most $1.5\sum_v y_v$. For nonnegative vertex costs $c_v$ the same proof bounds the minimum cost of a cover by $1.5\sum_v c_v y_v$. The comparisons with the matching number below use unit costs.

Take an optimal fractional cover satisfying the test above and an optimal fractional matching whose positive support has incidence girth at least 540. In checking the matching condition keep every vertex in each supported triple, even when the cover gives it weight zero. The [packing theorem](README.md) and LP duality give, if $H$ has at least one edge,

$$
\tau(H)\le 1.5\nu^{\ast}(H)\lt 2\nu(H).
$$

In particular this holds for every hypergraph of rank at most three with at least one edge, maximum degree at most five and Berge girth at least 270. For a hypergraph with no edges both optima are zero. No regularity, fractional decomposition or graph representation is required. For a simple graph take graph edges as vertices and its triangles as triples. This proves [Tuza's inequality](https://doi.org/10.1007/BF01787705) under the two girth and residual-degree conditions. Graph edges with $y=0$ or $y\ge2/3$ can be in arbitrarily many triangles. The hypotheses still constrain the positive matching support.

## Target probabilities

On the residual vertices set $q_i=1-1.5y_i$, so $0\lt q_i\lt 1$. We want an independent set containing each vertex with probability at least $q_i$. Its complement will then have the required expected cost. Each triple has $\sum q_i\le1.5$ and each pair has $\sum q_i\le0.5$. Treat a pair as a triple with a private, always present dummy of $q=1$.

Put

$$
A(q)=\max(0,(23q-13)/10),\qquad r(q)=q-A(q).
$$

Initially insert each vertex independently with probability $A_i=A(q_i)$. This cannot complete a triple, since three entries above $13/23$ have sum greater than $1.5$. The later target inclusion probability at time $t\in[0,1]$ is $A_i+t r_i$. The early insertions give priority to vertices of small cover weight. The important fact is that the equations for the distribution of later attempts can be solved separately on each triple.

For each triple solve the following system. The other two indices besides $i$ are $j,k$.

$$
B_i(0)=0,\qquad p_i=A_i+r_i B_i,\qquad B_i'=D_i=\frac{1}{1-p_j p_k}.
$$

Subscripts $e$ are implicit for this local system. The $p_i$ will be the inclusion probabilities in the branches with the parent constraint omitted.

### Local estimates

For every such triple and every $t\in[0,1]$ the following inequalities hold.

$$
0\le B_i\le 7/4,\qquad 1\le D_i\le3,\qquad
r_iD_i^5\le6,\qquad
A_i+r_i\int_0^1D_i^5\thinspace dt\le1-10^{-4}(1-q_i).
$$

If $q_i\le1/2$, also $r_iD_i^6\le12$ and $r_i\int_0^1D_i^6\thinspace dt\le1.5$. This last upper bound improves to $0.8$ on a padded pair. These estimates imply $p_i\le1$, since $D_i\le D_i^5$.

Here is a finite rational verification. While $B_i\le7/4$, the expression $A_i+r_i B_i$ increases weakly with $q_i$ as its slopes are $B_i$ and $(23-13B_i)/10$. Therefore it suffices to bound $B,D$ when $\sum q_i=1.5$. For the scalar estimates at $i$, inflate only the other entries, keeping any padding entry at one. This is always possible since two coordinates can sum to two. The comparison follows by the nondecreasing right sides in the variables $B$ and $q$, using local Lipschitz continuity wherever the denominators are positive. Alternatively the box proof below also bounds all componentwise smaller $q$ for $B,D$. It bounds the scalar estimates for each coordinate that stays in its original interval.

The checker bisects the cube of sorted triples, keeping every box that can meet the plane. It tightens the endpoints $l,u$ by the sum condition. Arithmetic uses integers in units of $1/S$ with $S=2^{25}$. Every upper multiplication and division rounds up. The upper initial masses and rates in the differential equation use $u$ by the preceding monotonicity. For the final inequalities the checker uses the full interval for $q_i$. Below the switch $13/23$, the fifth-power integral condition uses the upper endpoint of $q_i$ on that branch, with slack $0.001$. Above it the needed check on $K_i=\int D_i^5$ is $13K_i\le23-0.001$, by substitution. The sixth-power tests apply when $q_i\le1/2$. An entry equal to one requires $u_2=1$ after sorting with zero-based indexing.

For each time step of width $1/64$, first add $3/64$ to each current upper bound on $B$. The derivative tests on that trial box certify it by continuation from the left endpoint. Indeed $D_i\le3$ throughout the box, and the exact denominators stay positive. Along the true solution the functions $B_i,D_i$ and the positive integer powers of $D_i$ are increasing and convex. This follows from the equations, since $p_i$ are nonnegative and increasing, then $D_i$ increasing gives convexity of $B_i$, and the products $p_jp_k$ are convex. Thus the trapezoidal rule using upper endpoint bounds is an upper bound. Three successive refinements give the right endpoint and integral enclosures. A failed box is subdivided, and a depth failure would abort. All fixed-point products fit signed 64-bit arithmetic, with derivative powers at most $3^6$ before rounding and power-product numerators below $730S^2$.

Run the [integer checker](cover.cpp) using a C++17 compiler.

```sh
c++ -O3 -std=c++17 cover.cpp -o cover
./cover
```

Expect `21031 10 1581910` giving the accepted boxes, maximum depth and attempted time steps. The [independent reproduction](cover-review.md#independent-reproduction) uses different subdivisions and higher precision.

## From the estimates to independent sets

Besides the initial probability $A_i$, assign each vertex an unconditional arrival density

$$
f_i(t)=r_i\prod_{e\ni i}D_{ei}(t).
$$

Take independent choices across vertices. A vertex initially inserted gets no later clock. Unspent mass gives no arrival. For degree at most five the arithmetic-geometric mean inequality on the fifth powers, padding the product with ones, gives $f_i\le6$ and $A_i+\int f_i\le1-10^{-4}(1-q_i)$. For an isolated vertex these follow directly from $r_i=q_i-A_i$. At degree six, an incident pair implies $q_i\le1/2$ and $A_i=0$. Hölder's inequality gives

$$
\int f_i\le(1.5^2\cdot0.8^4)^{1/6}\lt 0.99 .
$$

The geometric mean of the pointwise bounds gives $f_i\le12$. Thus we may add density $10^{-5}(1-q_i)$ on $(1,2]$ to handle the finite-girth error. Process each arriving vertex by inserting it unless that would complete an edge.

First work in the universal covering tree of each incidence component, using independently sampled clocks at every lift. Its construction is legitimate by the decreasing-path argument below. When the parent constraint $e$ is omitted, the branches at the other incident constraints are independent. The probability that the two other vertices of constraint $h$ have both entered without $h$ by time $t$ is the product of their two branch probabilities. Before the parent vertex arrives that constraint cannot have blocked either one. Hence if the branch probabilities are $p$ from the local equations, the inclusion density at $i$ without $e$ is

$$
f_i\prod_{h\ni i,\thinspace h\ne e} D_{hi}^{-1}=r_iD_{ei}=p_{ei}'.
$$

The initial values are correct. These recursion equations have a unique solution among probabilities on $[0,1]$. At any time the supremum difference of two solutions is bounded by $120$ times the integral of the earlier supremum difference, by telescoping products using at most ten real neighbor entries and density at most twelve. Iteration gives zero. With all constraints present the density is $r_i$, giving inclusion probability $q_i$ at time one.

Each branch probability increases by at most $10^{-5}$ from time one to two. Thus every constraint allows an arrival with probability at least $1/3-2\cdot10^{-5}\gt 1/4$ on the late interval. Independence at the tree root gives a bonus at least $10^{-5}(1-q_i)/4^6$.

In the finite graph each vertex has at most ten real neighbors. The query at a root depends only on the initial flags and on chains of neighboring vertices with strictly decreasing positive arrival times. Initial flags are independent choices across vertices and require no further query. All the densities $f_i$ are nondecreasing on $[0,1]$, so they are bounded by $\min(12,1/(1-t))$ there. Adding the late envelope $10^{-5}$ gives a common density bound of integral at most $1+\log(12)+10^{-5}\lt 3.5$. The root's own continuous arrival probability is at most $1000(1-q_i)$, since $r_i\le1.3(1-q_i)$ and $D\le3$.

The probability of a decreasing chain of 128 positive times starting at this root is consequently at most

$$
1000(1-q_i)\frac{35^{127}}{127!}\lt 5\cdot10^{-15}(1-q_i).
$$

Indeed the chain has distinct vertices and we can drop the ordering relative to the first time, retaining the factorial for the other 127. The same reasoning excludes infinite chains almost surely in the covering tree. Couple all flags and clocks within radius 260 in the incidence graph to identical tree copies. This is a tree ball by the girth assumption, and each dependency step travels two incidence edges. No discrepancy is possible without such a chain. The discrepancy probability is smaller than the late bonus, proving the target marginals. The argument does not require a positive lower bound on the nonzero fractional weights.

## Scope and sources

For the graph application, the cover side alone permits arbitrarily many triangles on zero-weight edges. It can also accommodate arbitrary degree on paid edges even if they interact with the free vertices. The unresolved issue is how to handle many simultaneous constraints on interior-weight vertices. High girth by itself cannot give an unrestricted $1.5$ cover ratio. Take a cone over a triangle-free graph $J$ of large girth with independence number below $|V(J)|/4$. Moving any purchased base edge to one endpoint spoke shows $\tau=\mathrm{vc}(J)\gt 3|V(J)|/4$, whereas half weight on the spokes is a fractional cover. The incidence cycles project exactly to the cycles of $J$, since the base edges are private. Such $J$ exist by the elementary random graph argument. For fixed $g\ge270$, take $G(n,n^{-1+1/(2g)})$. The expected number of cycles shorter than $g$ is $o(n)$, and the expected number of independent sets of size $\lceil n/5\rceil$ is at most $2^n(1-p)^{\binom{\lceil n/5\rceil}{2}}=o(1)$, where $p$ is the edge probability. Delete one vertex per short cycle in a realization with $o(n)$ short cycles and no such independent set. This obstruction only concerns the cover ratio. The cone itself obeys Tuza by the ordinary matching bound for vertex cover.

[Chapuy, DeVos, McDonald, Mohar and Scheide, Theorem 2.3 and following example](https://arxiv.org/pdf/1012.0372v2#page=6) supply the fractional cover context and cone obstruction. The [Tuza synthesis, Appendix B.I](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md) explains the constraints of the zero/half case. The methods of [Nie and Verstraete](https://arxiv.org/abs/2005.00064v2) and [Bal and Bennett](https://arxiv.org/abs/2307.15601v1) for regular uniform hypergraphs motivated the tree process. No quantitative result from these papers is assumed.

On 24 December 2026 the targeted index searches included `high girth 3-uniform 3-hitting set approximation fractional vertex cover low degree`, `Tuza hypergraphs degree five Berge high girth overlaps site:github.com OR site:x.com`, `Tuza high girth fractional vertex cover linear 3-uniform site:x.com` and `3-uniform maximum degree 5 transversal high girth hypergraph Henning Yeo`. Results were limited, particularly for GitHub and X. No priority conclusion follows.

## A separate graph theorem allowing unrestricted triple degrees

This second argument needs **only packing-support girth** for its Tuza conclusion. It does not use the preceding independent-set clocks. Here all covers and matchings are unweighted in the objective.

Suppose a fractional triangle cover $y$ of a finite simple graph has no entry strictly between zero and $1/3$. Pay all entries at least $2/3$. Keep the zero entries $Z$ outside the cover. On the remaining graph edges $i$ of weights in $[1/3,2/3)$ put

$$
p_i=2-3y_i,\qquad h_i=\min(p_i,1-p_i).
$$

Let $J$ be the graph on those remaining edges, with $i,j$ adjacent if they complete a triangle with some edge of $Z$. Suppose

$$
2\sum_{ij\in E(J)}\min(h_i,h_j)\le \frac{40}{13}\sum_i h_i .
$$

Then $\tau\le1.5\sum_i y_i$, with the sum here over **all** graph edges. In particular it suffices that the graph induced by the $h_i\gt 0$ vertices in $J$ has maximum degree three. There is no bound on degrees contributed by triangles avoiding $Z$, or on the book numbers of edges in $Z$. An optimal fractional cover meeting this test, together with an optimal fractional packing of incidence girth at least 540 on its positive support, proves $\tau\lt 2\nu$ whenever a triangle is present.

### The cut and the pair graph

Every unpaid triangle touches $Z$ at most once by feasibility. The constraints in $J$ satisfy $p_i+p_j\le1$. Also $J$ is triangle-free. Three pairwise incident graph edges either form a triangle or share a common vertex. In the former case the third edge of each pair is outside $Z$. In the latter the three edges joining their tips would form a triangle inside $Z$, impossible.

Choose $t$ uniformly on $(0,1/2)$. Round each $p_i$ to $r_i=0$ below $t$, to $r_i=1$ above $1-t$ and to $1/2$ otherwise. Then $\mathbb E r_i=p_i$. The ones are independent in $J$ and have no neighbors among the halves. Write $L$ for the set of halves. The probability of $i\in L$ is $2h_i$ and of $i,j\in L$ is $2\min(h_i,h_j)$.

Independently color the original graph vertices by fair bits. Leave outside the cover all of $Z$, the crossing edges with $r_i=1$, and an independent set in $J$ among the crossing edges in $L$. These choices cannot leave a triangle. An unpaid triangle outside $Z$ cannot be entirely crossing, and one touching $Z$ has its pair covered. Each one survives with probability $1/2$. We need the expected size of the last independent set to be at least $\mathbb E|L|/4$.

### A degree estimate

Use a weakened finite form of [James Shearer, A note on the independence number of triangle-free graphs, II (1991)](https://doi.org/10.1016/0095-8956%2891%2990080-4), located with the query `Shearer independence number triangle free graph II 1991 f(d) recursion` on 24 December 2026. For a triangle-free graph an independent set has size at least $\sum_v f(d_v)$, where

$$
f(0)=1,\quad f(1)=1/2,\quad f(d)=\max(0,0.52-0.06d)\quad(d\ge2).
$$

For completeness let $\delta_d=f(d-1)-f(d)$ for $d\ge1$. These differences are nonnegative and nonincreasing. Direct substitution gives $(d+1)f(d)-d(d-1)\delta_d\le1$ for $d\ge1$. Try deleting a vertex and its neighbors and including the vertex. Sum the losses of the potential $\sum_v f(d_v)$ over all choices of deleted center. A vertex $v$ is itself removed in $d_v+1$ choices. When it remains, each lost neighbor raises its contribution by at least $\delta_{d_v}$, and there are $\sum_{u\sim v}(d_u-1)$ such losses over centers, since there are no triangles. The total increase is therefore at least $\sum_v d_v(d_v-1)\delta_{d_v}$, counting isolated terms as zero. Indeed on each edge the difference between the two expressions is $(\delta_{d_v}-\delta_{d_u})(d_u-d_v)\ge0$. Thus some center loses at most one unit of potential and induction proves the estimate.

Fix $L$ and let $d_i$ be degrees in $J[L]$. Conditional on $i$ crossing, its degree among the crossings has law $\mathrm{Bin}(d_i,1/2)$. Given the bits at the endpoints of $i$, each neighbor uses a different third graph vertex, since each triangle on $i$ with a zero edge supplies at most one neighbor. Those third bits are independent. No global independence of edge colors is used.

Write $g(d)=\mathbb E f(\mathrm{Bin}(d,1/2))$. Its second differences are nonnegative by adding two independent fair trials and taking one quarter the expected second difference of $f$. Thus the line through $g(3)=0.505$ and $g(4)=0.44$ supports $g$ at every integer. Consequently the expected independent-set size conditional on $L$ is at least

$$
\frac12\sum_{i\in L}(0.700-0.065d_i).
$$

The weighted hypothesis is precisely $\mathbb E\sum_{i\in L}d_i\le(40/13)\mathbb E|L|$. The last display therefore gives at least $\mathbb E|L|/4$ on averaging. The expected number of retained interior edges is at least $\sum_i p_i/2$. Since $1-p_i/2=1.5y_i$ on unpaid positive edges and the paid edges each have $1.5y_i\ge1$, the expected cover size is at most $1.5\sum_i y_i$.

The [examples in the review](cover-review.md#scope-against-prior-criteria) show that neither cover test implies the other. The cut argument still needs a cover with the gap above zero and controlled pair constraints. The clock argument handles arbitrarily small positive weights but limits residual degrees. Neither covers unrestricted high-girth triangle hypergraphs.
