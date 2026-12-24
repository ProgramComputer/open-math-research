# Overlapping exceptional layers in the matching complex

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Reviewed partial theorem.** [Independent agent-assisted review](review.md) covers the proof and the [finite calculation](verify.py). Lean and Rocq coverage is ⬜ None. No priority claim.

The [five-edge reservation argument](mixed/README.md) raises the overlap threshold from nine to nineteen and treats some dense families. The [chain argument](chains/README.md) treats even complete overlap when each color occurs at most three times across the exceptional layers. The small reservations below remain an alternative proof.

## Claim and translation

For a finite simple graph $G$, [Tuza's inequality](https://doi.org/10.1007/BF01787705) asks whether its minimum triangle edge cover $\tau$ is at most twice its maximum edge-disjoint triangle packing $\nu$. Suppose some set $M$ of marked edges meets **each triangle exactly once**. Form $F$ on the unmarked edges. Each triangle gives an edge joining its two unmarked edges, colored by its marked edge. Two adjacent graph edges determine at most one triangle, so $F$ is simple. A rainbow matching in $F$ is exactly a triangle packing. A cover consists of colors $Y\subseteq M$ and a vertex cover of $F-Y$, where deleting colors deletes all edges of those colors. Write $c$ for vertex cover number. Thus

$$
\tau=\min_{Y\subseteq M} (|Y|+c(F-Y)).
$$

This is Vamshi Jandhyala's [Hexagon 2612.03499v1](https://hexagonmath.org/pdf/2612.03499v1#page=8), equation (3), also [Zenodo](https://doi.org/10.5281/zenodo.25158026). An *ordinary* graph has no connected subgraph of minimum degree at least three with odd vertex cover number that decreases upon deletion of each edge. Put $Z=\mathrm{Cay}(\mathbb Z_{13},\lbrace \pm1,\pm5\rbrace)$.

**Theorem.** Suppose each component of $F$ is ordinary or is a copy of $Z$ with distinct colors on its 26 edges. Suppose every nonempty subfamily of those copies has a member with at most **nine** colors appearing in another member of that subfamily. Then $\tau\le 2\nu$. No restriction applies to overlaps with ordinary components.

For an independent vertex set $S$ meeting every triangle, mark all edges of $G-S$. Then $F$ consists of the disjoint neighborhood graphs $G[N(s)]$ for $s\in S$, with their edges colored by their counterparts in $G-S$. This gives a direct application. The [support-restricted examples](../../support-bound/README.md) explain why the ability to buy colors matters. [Jandhyala, Theorem 4.8 and §7](https://hexagonmath.org/pdf/2612.03499v1#page=12) reserves single triangles and incurs an additive loss $t-p$ for the transversal and matching numbers of exceptional color sets. We allow an ordered sequence of reservations of size one or two, and charge each extra loss to a distinct deleted color.

## Topological inputs

Use reduced simplicial homology over $\mathbb F_2$. Let $b(H)$ be the least $j\ge0$ with nonzero homology in dimension $j-1$ of the matching complex of $H$, taking the value 99 for an acyclic complex and truncating larger values at 99 **only for subgraphs of $Z$**. For ordinary graphs outside $Z$ use $b(H)=\lceil c(H)/2\rceil$ as a lower bound. In particular an edgeless graph has index zero. The inputs are [Jandhyala, Lemmas 4.1(iv), 4.2 and 4.3, pp. 8–10](https://hexagonmath.org/pdf/2612.03499v1#page=8).

* Matching complexes of disjoint graph components join, so their vanishing indices add by the augmented chain tensor product. Ordinary graphs have index at least $\lceil c/2\rceil$. The definition of ordinary is hereditary.
* For any finite colored simplicial complex and any nonnegative integer lower bounds $b_X$ for the indices on deleting the colors in $X$, with zero bound for deleting all colors, a rainbow face has size at least $\min_X(|X|+b_X)$. Applied below, the complex is the matching complex on the vertices remaining in $F$ after reservations. Its restrictions are exactly the matching complexes after further color deletions. Unused colors cause no difficulty.
* Every proper subgraph of $Z$ is ordinary. The [independent finite check](proper.py) also tests this premise directly. Indeed $Z$ is triangle-free and 4-regular by inspection of the four differences. [Proposition 4.7, pp. 11–12](https://hexagonmath.org/pdf/2612.03499v1#page=11) requires any triangle-free obstruction to have at least 13 vertices and, at equality, degree four everywhere. All residual graphs inside copies below are proper subgraphs.

## Local lemma and its check

For any $A\subseteq E(Z)$ of size at most nine, there is a matching $R$ of size $r=1$ or $2$ in $Z$ such that for **all** $D\subseteq E(Z)\setminus R$, with $H=(Z-V(R))-D$,

$$
c(Z-(R\cup D))\le 2 b(H)+r+|D\setminus A|. \tag{1}
$$

Here $V(R)$ denotes all endpoints. The right side decreases when $A$ is enlarged, so it suffices to check size nine. If $|D\setminus A|\ge r$, add the $2r$ endpoints to a cover of $H$ and use ordinariness. Otherwise test every subset of $A\setminus R$ as $D$, and for pairs also every such subset with one additional edge outside $R$. The program sometimes tests extra cases that already follow from a smaller budget.

With Python 3.10 or newer and no third-party modules, run

```sh
python3 verify.py
```

The expected output is

```text
Z cover, eta 9 4
shared edges 9 single / pair counts [2650284, 474266] orbits [51162, 9173]
```

The program partitions all $3{,}124{,}550$ nine-subsets using translations and multiplication by $1,5,8,12$ modulo 13. It checks disjointness and total size of the orbits. These permutations preserve adjacency. A second use of the permutations sends the first edge of $R$ to $01$ for caching. Vertex covers branch on an endpoint of any edge. The checker uses the ordinary lower bound first. If that fails, it lists matchings by cardinality and computes consecutive augmented boundary ranks by binary elimination. For $j$-edge matchings the Betti number is their count minus the two bordering ranks. The first positive value gives $b(H)$. The index 99 only supplies a finite lower bound for acyclic restrictions. The full $Z$ has index four and cover number nine, which explains why the unmodified ordinary argument fails.

## Assembly proof

Start with all copies active. While any remain, choose an active copy $Q$ sharing at most nine colors with other active copies. Let $A_Q$ be those edges. Apply (1) to choose $R_Q$ and reserve the corresponding triangles. Remove $Q$ and every other active copy hit by these reserved colors from the active list. A removed copy remains in the graph. Write $P$ for all reserved colors. The reserved triangles form a packing of size $|P|$ because distinct components have disjoint vertices in $F$, colors are injective within a selected copy, and no still-active copy has a previously reserved color.

For $X\subseteq M\setminus P$ let $K_Q$ in each original component be its graph after deleting $P\cup X$ and, for a selected copy, the endpoints of $R_Q$. Every unselected copy of $Z$ lost at least one edge. Every other unselected component was already ordinary. Apply the topological inputs to the graph after deleting $P$ and all reserved endpoints, with remaining color set $M\setminus P$ and bounds $\sum_Q b(K_Q)$. Deleting all remaining colors gives zero. A rainbow matching extends the reserved packing, hence

$$
\nu\ge |P|+\min_X\left(|X|+\sum_Q b(K_Q)\right).
$$

Buy the colors $P\cup X$. Each unselected component requires at most $2b(K_Q)$ additional vertices. For a selected copy the deleted edges apart from $R_Q$ form $D_Q$. Each color in $D_Q$ reserved at another step was reserved **later** and appeared in another then-active copy, so lies in $A_Q$. Thus $D_Q\setminus A_Q$ consists only of colors of $X$. No such color can occur in a later selected copy, which was active when $A_Q$ was formed. The colors charged by these sets are therefore pairwise disjoint, and injectivity within each copy gives $\sum_Q|D_Q\setminus A_Q|\le|X|$. By (1) the total cost is at most

$$
|P|+|X|+2\sum_Q b(K_Q)+|P|+|X|.
$$

Use a minimizing $X$ in the packing bound to conclude.

## Witness that the overlap condition adds cases

Arrange an odd cycle of $m\ge5$ copies of $Z$. In each copy use the disjoint edges $01$ and $34$ as left and right interfaces. Identify the right edge with the next left edge, consistently matching their endpoints. Each base vertex belongs to one copy or two consecutive copies. The supports of three pairwise adjacent vertices intersect pairwise, hence have a common copy on this cycle. Each copy is induced because its two-vertex overlaps are already edges. Thus the union is triangle-free. Add one independent hub per copy adjacent to its thirteen vertices. Additional independent hubs can each see twelve vertices in a single copy, giving ordinary layers. The exceptional color sets meet exactly along the odd cycle, with two shared edges per copy. Their packing number is $\lfloor m/2\rfloor$ and transversal number $\lceil m/2\rceil$. Thus Theorem 4.8's stated bound loses one, whereas (1) recovers the full inequality. This compares specific methods only.

## Limits and search

The remaining question is how to coordinate reservations without an overlap hypothesis. Exact-one marking itself fails on $K_5$, where three times the mark count would equal ten. This is a partial theorem only. The review includes a [separate computation of the local lemma](local.cpp).

On 2026-12-24 the web queries included `connectivity matching complex vertex cover nonbipartite triangle-free graph topological Hall Aharoni Haxell Ryser theorem line graph Meshulam K4`, `rainbow matching Aharoni nonbipartite properly edge-colored graphs "vertex cover" Ryser 3-graph bipartite hypergraph triangle-free list matching`, `Tuza conjecture topological Hall matching theorem triangle cover Ryser conjecture hypergraph edge coloring`, `Tuza Jandhyala Hexagon 2612.03499 triangle packing ordinary exceptional overlap github site:github.com`, and `site:x.com Jandhyala “Tuza” triangle-free 13 matching complex`. The main direct source was the Hexagon preprint cited above, whose identifier differs from arXiv's. GitHub and X web indexing is incomplete. [Its release page](https://hexagonmath.org/2612.03499v1) identifies Lean files for Theorem 1.1 and Corollary 1.2 only. The topological inputs used here are on paper.
