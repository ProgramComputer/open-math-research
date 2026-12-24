# Paired covers from fractional matching connectivity

24 December 2026. Reviewed partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), by ProgramComputer with Codex assistance. [Independent agent-assisted review](review.md). No priority claim. Lean or Rocq verification is ⬜ None. The unrestricted paired inequality remains open in this note.

The [triangle packing problem](https://doi.org/10.1007/BF01787705) asks whether a minimum triangle edge cover has size at most twice a maximum packing of edge-disjoint triangles. Here we prove this for graphs assembled from four-cliques with private opposite edges, subject to a bound on an auxiliary graph. The argument permits unbounded degrees and unbounded numbers of triangles on external edges. See the [application](#application-to-cells) for the exact assumptions. The [support obstruction](../support-bound/README.md) motivates allowing a cover to buy colors.

## Theorem

Let $P$ partition $2n$ vertices into mate pairs. Let $L$ be a finite multigraph on these vertices, with each edge joining distinct pairs. Give each edge one color from the finite set $D$ of used colors. Write $\rho$ for the maximum size of a matching with distinct colors. Form the simple graph $F$ by joining the mates and retaining all adjacencies of $L$.

Suppose every induced subgraph $H$ of $F$ satisfies $4\alpha(H)\ge |V(H)|$. Then there are $Y\subseteq D$ and a vertex cover $C$ of $L-Y$ containing at least one endpoint of each mate pair such that

$$
|Y|+|C|-n\le \rho.
$$

Here $L-Y$ deletes all edges of colors in $Y$. In particular, $|Y|+2(|C|-n)\le 2\rho-|Y|$. This suffices for the paired-cover part of the cell reduction.

Any four-colorable $F$ satisfies the hypothesis. So does a triangle-free $F$ of maximum average degree at most five over all induced subgraphs. Indeed, [Shearer, 1983, *A note on the independence number of triangle-free graphs*](https://doi.org/10.1016/0012-365X(83)90273-X) bounds the independence ratio at average degree $d$ by $(d\log d-d+1)/(d-1)^2$ from below, with the continuous extension at zero and one. This function is decreasing, as seen from the integral $\int_0^1 (1-t)/(1-t+td)\thinspace dt$. At five the value is $(5\log 5-4)/16\gt 1/4$.

One can increase the average degree bound to $11/2$, still with strict inequality in the independence ratio. As the independent review notes, [Radziszowski and Kreher, Theorem 5.1.1 and Proposition 5.1.4(c), pp. 76–77](https://combinatorialpress.com/article/ars/Volume%20031/volume-31-paper-6.pdf#page=12) give $13\alpha(H)\ge6N-m$ for triangle-free graphs on $N$ vertices and $m$ edges. Thus $13\alpha(H)\ge13N/4$ at average degree $d\le11/2$. Equality for nonempty $H$ requires $d=11/2$. Deleting the closed neighborhood of any vertex $v$ removes exactly $\sum_{u\sim v}d_u$ edges because its neighbors are independent. An independent set in the remainder can be extended by $v$. Applying the same inequality there and using equality in the original gives $7-6d_v+\sum_{u\sim v}d_u\le0$. Averaging and using the mean-square bound gives $7-6d+d^2\le0$, impossible at $11/2$.

## Proof

For a multigraph $K$ write $\nu^{\ast}(K)$ for its ordinary fractional matching number with vertex capacities one. We use the bound

$$
\rho\ge\min_{Y\subseteq D}\left(|Y|+\left\lceil\frac{\nu^{\ast}(L-Y)}2\right\rceil\right).
$$

To see this, represent each colored edge $xy$ of color $c$ by the triple $\lbrace c,x,y\rbrace$, keeping colors separate from vertices. Remove redundant copies with identical endpoints and color. The matching number of this hypergraph is $\rho$. For $S\subseteq D$ its link on $S$ is the multigraph of edges with colors in $S$. The Aharoni–Berger–Meshulam fractional matching bound, as stated in [Aharoni, Berger, Guo and Kotlar, Theorem 3.10](https://doi.org/10.1007/s00493-025-00178-8), gives homological connectivity plus two at least $\lceil\nu^{\ast}/2\rceil$ for its matching complex. Parallel edges do not affect the fractional optimum. For the connectivity bound one can also remove a parallel copy $xy$ and add it back as a vertex of the matching complex over the link given by deleting $x,y$. Induct on the number of edges. Deleting those endpoints loses at most two in fractional matching weight, so the usual cone attachment bound gives the same guarantee. If the displayed minimum is $r$, each link has connectivity plus two at least $|S|-(|D|-r)$. Apply [Aharoni, Berger, Briggs, Segal-Halevi and Zerbib, Corollary 3.3, p. 8, v1](https://arxiv.org/pdf/2011.01053v1#page=8) with deficiency $|D|-r$. This proves the bound. This use of color deletions follows the strategy of [Jandhyala, §4, especially Lemma 4.3 and Theorem 4.4](https://hexagonmath.org/pdf/2612.03499v1#page=10).

Fix a minimizing $Y$, and put $K=L-Y$. Take an extreme minimum fractional vertex cover of $K$ with values in $[0,1]$. Its cost equals $\nu^{\ast}(K)$ by linear programming duality. Its values are zero, one half or one. Indeed, vertices strictly between zero and one are joined by tight edges only to other such vertices. On a bipartite component of those tight edges one could perturb the two sides by equal and opposite small amounts in either direction, contrary to extremality. On any other component an odd cycle forces every value there to be one half.

Write $U,B,W$ for the three value classes in order. No $K$-edge joins $U$ to $U\cup B$. Let $s$ count vertices of $U$ whose mates lie outside $U$. Choose all $s$ of these and one representative of each pair inside $U$. This gives $(|U|+s)/2$ vertices. From $B$ discard vertices mated to $U$, at most $s$ vertices. On the rest of $B$ the hypothesis gives an independent set in $F$ of size at least $(|B|-s)/4$. The two chosen sets together are independent in $K\cup P$. Their total size is at least

$$
\frac{|U|}2+\frac{|B|}4+\frac{s}4
=n-\frac{\nu^{\ast}(K)}2+\frac{s}4,
$$

since $\nu^{\ast}(K)=|W|+|B|/2$. Their complement $C$ gives $|C|-n\le \nu^{\ast}(K)/2$. The matching bound now proves the theorem.

**Strict form.** Suppose $L$ is nonempty, $F$ is triangle-free and $4\alpha(H)\gt |V(H)|$ on all nonempty induced subgraphs of $F$. Then the cost $|Y|+2(|C|-n)$ can be made strictly less than $2\rho$. Otherwise the proof forces $Y$ empty and $s=0$. The strict bound on $B$ forces $B$ empty as well. Then $W$ is nonempty, since $L$ has an edge. Choose one vertex in $W$ and one vertex per mate pair of $U$ avoiding its neighbors. This is possible because both vertices of a pair cannot be adjacent to a common vertex in a triangle-free graph. The resulting independent set has size $|U|/2+1$, which improves the previous choice.

## Application to cells

Suppose every triangle of a simple graph has exactly two positive edges and one zero edge, and the positive edges partition into the four spokes in edge-disjoint copies of $K_4$. Each cell's other two edges are opposite zero edges. Suppose each of these two zero edges belongs only to the two triangles it has in the cell. Other zero edges are called external. The words positive and zero refer only to an edge partition. Each positive edge in a cell is a spoke. The two opposite pairs of spokes in a cell are the two literals of one mate pair. Each external triangle joins the literals containing its two spokes in $L$, with the external edge as its color. Its spokes come from different cells because any triangle using two spokes in a cell would already be internal.

A rainbow matching supplies $\rho$ external triangles. In each cell at most one spoke per literal has been used. If two were used, they come from different literals and are adjacent. The two remaining spokes are then adjacent too. In all cases there is an internal triangle on unused spokes. Its zero edge is private. The resulting packing has size $n+\rho$. For a cover take both spokes of every literal in $C$ and the external edges of $Y$. Each internal triangle uses a spoke of each literal. The cover therefore costs $2|C|+|Y|\le 2(n+\rho)$ under the theorem's hypothesis.

Here $F$ is triangle-free. Two cells share at most one vertex. Conflicts between their literals use one spoke in each through that common vertex. They form a matching between the two literal pairs. Indeed, two conflicts using the same literal in one cell would use its same spoke at the common vertex. Its outer endpoint would be adjacent to both outer endpoints in the second cell, creating a third triangle on a private zero edge there. This rules out triangles in $F$ through a mate edge. If three pairwise intersecting cells have three different intersection vertices, these vertices form a triangle using one edge of each cell. All three edges must be positive by privacy, a contradiction. So a triangle of three different cells has a common center. At that center each literal supplies only one spoke, and the three outer endpoints would form an all-zero triangle. This proves the assertion. Similarly, an external edge cannot meet two spokes of one cell in external triangles, since this would again give a third triangle on the opposite private edge. In particular every color appears at most once per mate pair.

Consequently the argument applies whenever each literal has degree at most four in $L$. In particular, if each positive spoke belongs to at most four triangles, two of those triangles are internal, so its literal contributes at most four external triangles across both spokes. External zero edges may have arbitrary multiplicity, and the maximum degree of the original graph is unrestricted. More generally it suffices that every nonempty induced subgraph of $F$ has average degree at most $11/2$. Under either bound, the strict form gives $\tau(G)\le 2\nu(G)-1$ whenever an external triangle exists. If there are no external triangles, disjoint cell edge sets give $\tau(G)=2n$ and $\nu(G)=n$ because within a cell every two triangles meet in an edge and two opposite edges cover all four triangles.

## Scope of the method

The fractional estimate alone cannot settle all cases. For $L$ the complete $n$-partite graph with the $n$ mate pairs as parts, each edge given a distinct color, the fractional matching number is $n$ for $n\ge2$, while $n-\alpha(F)=n-1$. The failure of the half-fractional estimate for $n\gt 2$ is compatible with $\rho=n$. The maximum degree of an individual color is one.

A useful induction removes the endpoints $x,y$ of an edge of color $c$, fuses the two remaining mates into a new pair, discards newly forbidden edges between those mates and deletes color $c$. The new rank is at most $\rho-1$, and a partial assignment on the residual pairs lifts after purchasing $c$. Define $g=2\rho+\max_I(2|I|-|D(I)|)-2n$, with $I$ meeting each pair at most once and $D(I)$ its induced colors. The lift gives $g\ge g'-1$. A failure of $g\ge0$ with the fewest pairs among all paired instances must have $g=-1$ and every such residual instance must have $g'=0$ and rank $\rho-1$. If deleting any two literals alone lowers the rank, fuse their mates in the same way when necessary, without paying a color. Induction would settle the instance. Thus every two literals can be simultaneously missed by some maximum matching in a minimal counterexample.

The value $g=1$ is possible at every rank $r\ge2$. Use $r$ core pairs with all cross-pair edges in arbitrarily many colors, say $2r+2$ distinct parallel colors on each cross-pair edge. Add one more pair with all its edges to the core in one fresh color. There is a rainbow perfect matching on the core. A perfect rainbow matching on all pairs would need two edges of the fresh color. The best assignment selects one external and one core literal at a cost of one, as any two core literals would incur at least $2r+2$ colors. This proves the claim.

## Exploratory computation

The [script](tight.py) requires Python and `python-sat` with CaDiCaL 1.9.5. The run used Python 3.12 and python-sat 1.9.dev27. In this directory run

```sh
python3 tight.py 2,1,2 3,1,2 4,1,2 4,2,4 5,2,4 5,3,6 5,3,7
```

Each input triple denotes $n,r,k$. The solver seeks $k$ nonempty colors on $2n$ vertices with rainbow rank at most $r$, requiring every partial transversal of size $l$ to induce at least $2(l-n+r)$ colors. This is a necessary condition for $g\le0$ at rank $r$. Each result was unsatisfiable as recorded in [the run log](tight.txt). These are solver runs without independent certificates, limited to the stated triples. They are unnecessary for the proof.

## Screening

Preliminary searches on 24 December 2026 included `"rainbow matching" "independent transversal" paired vertices 2-SAT graph matching 2 deficiency`, `"(1,2)-partite" matching cover counterexample hypergraph Aharoni bipartite Ryser K4 transversal bound`, `"Tuza" "rainbow matching" Jandhyala vertex cover matching complex`, `"fractional matching" "matching complex" "Aharoni" connectivity eta hypergraph simplicial domination fractional width`, `site:github.com "Tuza" rainbow matching double cover literals` and `site:x.com rainbow matching Tuza Jandhyala vertex cover 2026`. No exact paired claim surfaced. GitHub and X were searched through public web indexing, which is incomplete. The general target here is a proposed auxiliary statement, with no priority claim. The matching-complex lower bound is already known, as credited above.
