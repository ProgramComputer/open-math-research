# Restricting triangle covers to the support of a fractional optimum costs a sharp factor four against packing

**Reviewed research result, 24 December 2026.** This is a negative answer to the [support restriction in TUZA-09, Section 7](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-09/notes/LP_GEOMETRY.md#L82-L102). The supremum is four even in the graph-derived cases. [Tuza’s unrestricted conjecture](https://doi.org/10.1007/BF01787705) remains open. The result is part of [#343](https://github.com/ProgramComputer/open-math-research/issues/343). The construction and proof were developed by ProgramComputer with Codex assistance.

**Formal verification is ⬜ None for the sharp theorem.** [Blind agent-assisted review](report.md) · [Independent reconstruction](independent.py) · [Proof checks](#exact-checks) · [Prior work and search limits](../rainbow-bound/sources.md)

AI Math Experiments stated the [abstract question R in Section 6, p. 18](https://github.com/pappa211/ai-math-experiments/blob/e93e3c8b5a04b561190d02dd4c6092bc0903b1bf/papers/tuza-further-investigations/main.md#L520-L528). The [smaller disproof of R](../rainbow-bound/README.md) has a separate Lean proof. It cannot by itself rule out a result for triangle incidences. The family below addresses that distinction. The upper bound is a consequence of Füredi’s theorem. We make no priority claim.

## Statement

Let $J$ be a finite simple triangle-free graph, properly edge-colored with color set $C$. A rainbow matching consists of disjoint edges of distinct colors. Write $\rho$ for its maximum size, and $\mathrm{vc}(J)$ for the minimum size of a vertex cover. Assume there are nonnegative weights $x_e$ such that

$$
\sum_{e\ni v}x_e=1\quad(v\in V(J)),\qquad
\sum_{e\text{ of color }c}x_e\le 1\quad(c\in C).
$$

Question R asks whether $\mathrm{vc}(J)\le 2\rho$. The answer is negative.

**Theorem.** On nonempty instances of R, the supremum of $\mathrm{vc}(J)/\rho$ is four. The same supremum holds with *all* the following additional restrictions.

1. The instance comes from the complete family of triangles of a finite simple graph $G$. Its edges split into $B$ and $Z$, every triangle has exactly two edges in $B$, and the vertices of $J$ are the edges of $B$. Each triangle gives one edge in $J$ between its two $B$-edges, colored by its $Z$-edge.
2. The graph with edge set $B$ is bipartite. Assigning value $1/2$ on $B$ and zero on $Z$ gives the **unique** optimal fractional triangle edge cover.
3. There exists a feasible assignment with every $x_e$ positive and all color constraints strictly slack. Only the optimal fractional cover is asserted unique.
4. The original graph satisfies $\tau(G)\le 2\nu(G)$, where $\tau$ is minimum triangle edge cover size and $\nu$ is maximum edge-disjoint triangle packing size.

The distinction in (4) matters. Under (1), $\rho=\nu(G)$, but $\mathrm{vc}(J)=\tau_B(G)$ counts only covers using edges of $B$. The unrestricted cover number is

$$
\tau(G)=\min_{Y\subseteq Z} \bigl(|Y|+\mathrm{vc}(J-Y)\bigr),
$$

where $J-Y$ deletes edges with colors in $Y$. Indeed, after purchasing the colors of $Y$, the remaining triangles require exactly a vertex cover of this residual graph. See also [Jandhyala, eq. (3), p. 8](https://hexagonmath.org/pdf/2612.03499v1#page=8) for this translation.

For completeness, $J$ in (1) is simple because two graph edges determine at most one triangle. The coloring is proper because distinct triangles on the same $Z$-edge have no further edge in common. Three pairwise incident $B$-edges in $G$ must form a star since $B$ is triangle-free. If they give a triangle of $J$, its three colors form a triangle entirely in $Z$, which is impossible. Every packing in $G$ is exactly a rainbow matching in $J$ because common $B$-edges are endpoint conflicts and common $Z$-edges are color conflicts.

## An 18-vertex obstruction to R

For $q=0,1,2,3$ put a cycle on the consecutive vertices $4q,4q+1,4q+2,4q+3$ in that order. Alternate the colors $2q$ and $2q+1$, starting with color $2q$ on the first edge. Add an isolated pair $16,17$ as one edge. Between each pair of consecutive cycles indexed by $2h,2h+1$ for $h=0,1$, add the matching from $8h+i$ to $8h+4+\pi(i)$ for $0\le i\lt 4$, where $\pi$ swaps 1 and 2. These eight matching edges and the isolated edge all have color 8.

This is simple and properly colored. A triangle crossing cycles would need two incident matching edges. Assign $1/2$ on each cycle edge, one on the isolated edge and zero on the eight crossing edges. Every vertex and color sum equals one.

A rainbow matching uses at most one edge of each cycle, since its opposite edges have the same color. It uses at most one additional edge of color 8. Choosing the first edge in every cycle and the isolated edge proves $\rho=5$.

In a joined pair of cycles, an independent set of four would take opposite pairs on both cycles. The matching maps either opposite pair to adjacent vertices, so its two remaining available vertices on the other cycle are adjacent too. Three independent vertices exist by taking an opposite pair and either available vertex. The independence number is $3+3+1=7$, so $\mathrm{vc}=18-7=11\gt 10$.

This instance does not satisfy (1). In every realization a path of four distinct $J$-vertices with colors $r,s,r$ must have its endpoints joined by an edge of color $s$. Indeed, the outer two triangles on the same $Z$-edge $uv$ have tips $a,b$. The middle pair of $B$-edges must meet, so up to swapping $u,v$ they are $ua,ub$. Hence $ab$ is present in $Z$, giving the triangle $vab$ as well. In the example the path $4,0,1,6$ lacks its closing edge $46$. The next construction satisfies the full graph requirement.

## Upper bound

For each edge $uv$ of color $c$, form the triple $\lbrace u,v,c\rbrace$ in the disjoint union of vertices and colors. These triples have matching number $\rho$. Their maximum fractional matching weight $\nu^*$ equals $|V(J)|/2$ by summing the vertex capacities and using the given feasible vector.

The estimate $\nu^*\le 2\rho$ is known. In [Füredi, 1981, §2, Theorem, p. 157](https://users.renyi.hu/~furedi/PUBS3/furedi_007_cca1981_fractional_matchings.pdf#page=3), [DOI](https://doi.org/10.1007/BF02579271), take $r=3,p=0$ and use fractional duality. A rank-three projective plane would have seven triples and degree three at each of its points. Counting color incidences in such a subfamily gives seven on one hand and a multiple of three on the other. The proof below also follows the extreme-point argument of [Parekh and Pritchard, Lemmas 1 and 3, pp. 5–6](https://arxiv.org/pdf/1604.00322v1#page=5), [published version](https://doi.org/10.1007/978-3-319-18263-6_18), specialized to two vertices and one color.

For any nonempty family of such triples, take a maximum fractional matching at an extreme point $w$ of the packing polytope. If $m$ entries are positive, the tight capacity rows restricted to these $m$ columns have rank $m$. Otherwise a nonzero common null vector on the support permits small perturbations in both directions, preserving nonnegativity and all inequalities. Suppose all entries are below $1/2$. Then each of $m$ independent tight rows meets at least three support columns. There are only $3m$ incidences, so the selected rows account for all of them. On these columns the sum of the vertex rows minus twice the sum of the color rows vanishes. This contradicts independence.

Thus some triple $e$ has $w_e\ge 1/2$. Remove all triples meeting $e$, losing mass at most $3-2w_e\le 2$ by summing its three capacities and correcting the triple counting of $e$. The residual matching number is at most $\rho-1$ since $e$ can be appended. Induction from the empty family gives $\nu^*\le 2\rho$. Therefore $\mathrm{vc}(J)\le |V(J)|-1\le 4\rho-1$ in every nonempty instance.

## Realizable construction

The construction combines many edge-disjoint copies of $K_4$ with a smaller set of extra edges. Each copy of $K_4$ allows at most one packed triangle. The extra edges make large independent sets difficult in the auxiliary graph, yet a cover can buy all those extra edges at low cost.

Take a finite connected triangle-free nonbipartite graph $H$ with $d$ vertices, $m$ edges, maximum degree $\Delta$ and independence number $\alpha$. Choose an integer $t\ge8\Delta$. Write $i,j$ for vertices of $H$, and $k,\ell$ for residues modulo $t$. Use four disjoint types of vertices

$$
a_{ijk},\quad b_{ij\ell},\quad c_{ik\ell},\quad d_{jk\ell}.
$$

The four types omit respectively the fourth, third, second and first coordinates of a quadruple. Here $d_{jk\ell}$ denotes a vertex, distinct from the integer $d$. For each quadruple $(i,j,k,\ell)$, call the four indicated vertices $a,b,c,d'$ the vertices of a **cell**. Add the complete graph on them. Put $ab$ and $cd'$ into $Z$ and all four cross edges into $B$. Each of the six possible edge types in a cell determines the full quadruple by its endpoints, so cell edge sets are pairwise disjoint. Their count is $N=d^2t^2$.

For fixed $k$, place a copy of the Cartesian product $H\square H$ on the vertices $a_{ijk}$ with coordinates $(i,j)$. In this product one coordinate stays fixed and the other traverses an edge of $H$. Similarly place a copy on each set of $b$-vertices with fixed $\ell$. Call these the global edges. They also belong to $Z$. There are $L=4dmt$ global edges because each product has $2dm$ edges and there are $2t$ products. Add no other edges.

### Enumeration of all triangles

The graph on $B$ is bipartite between the types $a,b$ and $c,d'$. Within $c,d'$ the edges of $Z$ form disjoint complete bipartite graphs on fixed $(k,\ell)$. Within $a,b$ the $Z$-edges of a single type lie in triangle-free Cartesian products. A triangle using both types $a,b$ would have two same-type vertices of equal coordinates $(i,j)$ through their common opposite-type neighbor, precluding adjacency. Thus $Z$ is also triangle-free. Every triangle has exactly two $B$-edges.

* For $ab$ from a cell the two common $B$-neighbors are precisely that cell's $c,d'$. For $cd'$ the common $B$-neighbors are precisely its $a,b$. These account for all four cell triangles.
* A global $a$-edge at index $k$ changing $j$ has common $B$-neighbors $c_{ik\ell}$ for the $t$ choices of $\ell$. An edge changing $i$ instead has neighbors $d_{jk\ell}$ for those same choices. For $b$-edges, fix $\ell$ and vary $k$.

Consequently there are exactly $4N+tL$ triangles. Each $B$-edge at a $c$-vertex lies in two cell triangles and $\deg_H(j)$ global triangles. At a $d'$-vertex the latter count is $\deg_H(i)$.

### A strictly positive packing and the unique fractional cover

Use the following integer numerators over denominator $4t$ for a fractional triangle packing.

| Triangle | Numerator |
|---|---:|
| Global | $2$ |
| $acd'$ or $bcd'$ | $2t-1$ |
| $abc$ | $2t+1-2\deg_H(j)$ |
| $abd'$ | $2t+1-2\deg_H(i)$ |

These numerators are positive. The load numerator of $ac$ or $bc$ is $(2t-1)+(2t+1-2\deg_H(j))+2\deg_H(j)=4t$. The same computation for $ad',bd'$ uses $i$. A global edge has numerator $2t$, a $cd'$ edge has $4t-2$, and an $ab$ edge has $4t+2-2\deg_H(i)-2\deg_H(j)\le4t-2$ since $H$ has no isolated vertices. This proves positivity, vertex saturation and strict color slack.

Summing over the $4N$ edges of $B$ gives total packing weight $2N$. The fractional cover $1/2$ on $B$, zero elsewhere, is feasible of this same cost. For equality in weak duality, any optimal fractional cover must vanish on every strictly slack edge of $Z$ and be tight on every triangle because every triangle packing weight is positive. Thus its values at adjacent vertices of $J$ sum to one.

The global triangles alone partition the vertices of $J$ into $4dt^2$ copies of $H$. For fixed $k,\ell$, fix one of $a,b$ and one of $c,d'$. In the $c$ case fix $i$ and vary $j$, and in the $d'$ case fix $j$ and vary $i$. The preceding enumeration gives exactly the edges of $H$ in the varying coordinate. On any connected nonbipartite graph, values summing to one at adjacent vertices must be $1/2$ everywhere, first around an odd cycle and then by connectivity. This proves uniqueness of the optimum. It also gives

$$
\tau_B(G)=\mathrm{vc}(J)\ge 4N-4dt^2\alpha=4N(1-\alpha/d).
$$

### Exact packing number

At most one triangle of each cell can be packed, as two triangles in a $K_4$ share an edge. Every other triangle uses a global edge. Thus $\nu\le N+L$.

To attain this bound, properly color the edges of $H\square H$ by integers $0,\ldots,4\Delta-1$. A greedy procedure works since the maximum degree is at most $2\Delta$, so an edge has at most $4\Delta-2$ incident competitors. For each global $a$-edge with index $k$ and product color $p$, choose the triangle above it with $\ell-k=p$ modulo $t$. For each global $b$-edge with index $\ell$ and product color $p$, choose the triangle with $\ell-k=4\Delta+p$ modulo $t$.

Each chosen triangle uses one $B$-edge in each of its two endpoint cells. Within a cell the residue $\ell-k$ determines the side $a$ or $b$ and the product color, because the two palettes are disjoint modulo $t$. The corresponding product vertex $(i,j)$ has at most one incident edge of that color. Hence every cell loses at most one edge of $B$ to these choices. All chosen global triangles are disjoint in edges. Each cell still has a triangle avoiding its lost edge, since each edge of a $K_4$ lies in just two of its four triangles. Appending one such triangle per cell proves $\nu=N+L$.

The disjoint cells each require two edges to cover all four triangles. Conversely all of $Z$ is a cover. We obtain

$$
2N\le\tau(G)\le 2N+L\le 2\nu(G),\qquad
\frac{\tau_B(G)}{\nu(G)}\ge\frac{4(1-\alpha/d)}{1+4m/(dt)}.
$$

### Sharpness

Triangle-free graphs with arbitrarily small independence ratio are classical. See [Erdős, *Graph Theory and Probability*, (4) on p. 34 and proof on pp. 35–37](https://doi.org/10.4153/CJM-1959-003-9), taking $k=3$. Here is a direct existence proof. On $n$ vertices take independent edges of probability $n^{-3/4}$. The expected number of triangles is at most $n^{3/4}/6$. By Markov's inequality the probability of more than $n/2$ triangles tends to zero. With $s=\lceil n^{9/10}\rceil$, the probability of any independent set of size $s$ is at most

$$
2^n\exp\left(-n^{-3/4}\binom{s}{2}\right)=o(1)
$$

because $2(9/10)-3/4\gt 1$. For all sufficiently large $n$ both desired events hold simultaneously for some graph. Delete a vertex from each surviving triangle until there are none. At least $n/2$ vertices remain, with independence number below $s$. Some connected component has independence ratio at most the overall ratio by weighted averaging. For large $n$ this ratio is below $1/2$, so that component is nonbipartite. This supplies the required $H$ with $\alpha/d\to0$.

Now choose $t$ for each $H$ large enough that $4m/(dt)\to0$, still with $t\ge8\Delta$. The lower bound tends to four and the upper bound is strictly below four on every nonempty instance. Along the same sequence $\tau/\nu\to2$ and $\tau_B/\tau\to2$. In particular, the restricted-cover obstruction persists even with a unique optimum and positive weight on every triangle. Choosing a different optimal fractional solution cannot remedy it.

## A finite graph certificate

Take $H=C_5$ on $\mathbb Z_5$, $t=21$. Each of the $4dt^2$ copies of $C_5$ above contributes at most two vertices to an independent set. For equality, in each cell take $ac,bd'$ if $i+j\in\lbrace 0,2\rbrace$ modulo five, take $ad',bc$ if $i+j\in\lbrace 1,3\rbrace$, and take no vertices otherwise. In a cell the selected pair consists of disjoint edges, hence is independent in $J$. On each copy of $C_5$ the two selected positions differ by two, hence no global triangle conflicts. This gives

$$
N=11025,\quad L=2100,\quad \nu=13125,\quad
\tau\le24150\lt 2\nu=26250\lt 26460=\tau_B.
$$

The example is large to keep the product construction and its proof uniform. No minimality claim is intended.

## Exact checks

Use Python 3.10 or newer, with assertions enabled. No third-party modules are needed. In this folder run

```sh
python3 verify.py
```

Expected output follows.

```text
abstract J: n=18 m=25 vc=11 rho=5, rainbow counts {0: 1, 1: 25, 2: 208, 3: 768, 4: 1280, 5: 768}
G(d=5,t=21): vertices=5460 edges=68250 triangles=88200 B=44100 Z=24150 nu=13125
C5: alpha(J)=17640 tau_B=26460 2nu=26250
G(d=6,t=24): vertices=8640 edges=127872 triangles=165888 B=82944 Z=44928 nu=24192
```

[The checker](verify.py) enumerates all vertex subsets and rainbow matchings of the small example. For the graph construction it builds $G$, independently enumerates triangles by common neighbors, reconstructs $J$, and checks the integer loads, proper coloring, triangle-freeness and the edge-disjoint packing. It verifies the partition into copies of $H$ and the matching independent-set certificate for $C_5$. A second run with a pendant vertex added to $C_5$ tests the formulas for unequal degrees. The proof above supplies the universal estimates and limiting argument.

The [independent check](independent.py) uses a separate reconstruction from the vertex labels. Run `python3 -B independent.py` with assertions enabled. It also checks the boundary case $t=16$ for the pentagon. See the [review table](report.md) for the counts. The two programs are finite cross-checks. The argument for all orders is given above.

## Scope and search record

The failed approach was to round the fractional cover using only its positive edges. The remaining question is how to choose a set $Y$ of colors to delete so that $|Y|+\mathrm{vc}(J-Y)\le 2\rho$ in general graph-realizable instances. [Jandhyala, §4](https://hexagonmath.org/pdf/2612.03499v1#page=8) proves this for certain classes via the matching complex. These examples do not rule out that approach.

On 24 December 2026 preliminary web queries included `"rainbow matching" "fractional" "vertex cover" properly edge colored triangle-free graphs Ryser connectivity Aharoni Jandhyala Tuza`, `Tuza conjecture matching complex Jandhyala rainbow fractional triangle cover 2026 2612`, `site:github.com "Tuza" "rainbow matching" fractional colored graph triangle cover vertex cover`, `site:x.com "Jandhyala" "Tuza" rainbow matching triangle packing`, `site:x.com "rainbow matching" "fractional" vertex cover Aharoni`, and `hypergraph 3 uniform bipartite tau≤2ν linear rainbow matching triangle free bipartite hypergraph Ryser 2026`. No directly matching resolution surfaced. Search indexing of GitHub and X is incomplete. No claim of priority follows from this screen. The upper bound uses known results, credited above.
