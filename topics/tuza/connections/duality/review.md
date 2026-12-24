# Independent review of the boundary argument

**Verdict on 24 December 2026.** Pass for the stated necessary conditions and the induced-deletion bound. This agent-assisted review covers the [mathematical argument](README.md) and the [finite example](check.py). It makes no claim of historical priority. Lean and Rocq coverage is ⬜ None.

## Claim and assumptions

[Zsolt Tuza, *A conjecture on triangles of graphs*, 1990, abstract](https://link.springer.com/article/10.1007/BF01787705) bounds the number of edges needed to meet all triangles when at most $k$ triangles can be packed edge-disjointly. Taking $k=\nu(G)$ gives the target $\tau(G)\le 2\nu(G)$, which also implies the formulation for every upper bound $k$. Both quantities in this argument use edges of a finite simple graph. The argument requires that every proper edge subgraph of the hypothetical counterexample satisfies Tuza's inequality. It yields necessary conditions under that hypothesis. It leaves the existence of a counterexample open.

## Boundary calculation

Adding back one deleted edge costs at most one cover edge. Monotonicity of the packing number and integrality give $\tau(G)=2\nu(G)+1$. The graphs on $C-I$ and $F\cup I$ share no edges, so their packing numbers sum to at most $\nu(G)$. A crossing triangle avoiding $J$ has every edge in $F\cup I$. A triangle internal to $C$ avoiding $J$ lies in $C-J$. Thus the proposed union of covers and $J$ is sufficient. Substitution gives exactly the displayed boundary inequality. The nonemptiness condition on $C-I$ ensures that $F\cup I$ is proper.

For tight $C$, equality in the deletion cost $|J|+\tau(C-J)\ge\tau(C)$ means precisely that a minimum cover can include $J$. The packing loss vanishes precisely when a maximum packing avoids $I$. In the more general contradiction with $P,W$, take $J=B\cap W$. The packing survives in $C-I$, and $W-J$ covers $C-J$. Thus the right side is at most $|W|-2|P|\le0$. Nonempty $P$ ensures the required properness.

I checked the small cases including $B=\varnothing$. A singleton in any tight proper graph is avoidable by integrality. A nonavoidable pair lowers the packing number by at least one and the cover number by at most two, forcing equality in both changes and hence eligibility. This gives a forbidden split for at most two boundary edges. At size three a nonavoidable pair or eligible singleton would also give such a split. The whole boundary is unavoidable by taking $J=\varnothing$. These facts force the exact deletion costs in the proposal. For every proper $I\subsetneq B$, the right side is one. Both nonnegative terms therefore vanish.

The resulting additivity at $I=\varnothing$ justifies augmenting by a crossing triangle. Avoiding a pair in $C$ and a singleton in $F$ would allow the augmentation, so crossing triangles each use one edge of $C$. Their exterior pairs are unavoidable and hence eligible in $F$. For $b\ne c$, the same augmentation works against a packing in $F\cup\lbrace c\rbrace$ avoiding the pair at $b$, because a maximum packing in $C$ can avoid both $b$ and $c$. Every minimum cover of this transfer lies in $F$ since it already needs $\tau(F)$ edges there. The pairwise intersections and empty triple intersection of the cover families follow.

One exposition point concerns $k=1$. The four faces forced by two triangles and a third missing their shared edge form a $K_4$. A triangle using an external vertex can share at most one clique edge and cannot meet all four faces. Opposite-edge pairs therefore give minimum covers through each internal triangle edge. For general $C$ one should recall that **at least one** edge of $B$ lies in such a triangle, since the full boundary is unavoidable. This suffices even if $C$ has edges outside all its triangles.

## Induced deletions and the cited equality theorem

After deleting $D=E(G[U])$, any crossing triangle without a deleted edge would belong to one triangle component of $H$. Thus each boundary edge touches $U$, which is independent in $H$. In the proposed $K_4$ packing no packed edge touches the chosen vertex. In the $K_5$ packing only $ua,ub$ do, and both are bought. The two cliques' covers leave bipartite graphs, so the packing and cover contradiction applies to either literal support.

I compared [Haxell, Narins and Szabó, arXiv:1401.0171v3, Theorem 1.1 and Definitions 1.3–1.6, pp. 2–5](https://arxiv.org/pdf/1401.0171v3#page=2) with the cited [TUZA-1–26 synthesis, §2 and Appendix B.R](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md). The triangle hypergraph on graph edges is 3-uniform, and rainbow labels give the three vertex classes. Matchability supplies completions in $W$ for all three pairs of a central triple. In a simple graph these pairs uniquely determine their completions. The central graph edges must be three spokes, whose rim would give a hyperedge entirely in $W$, contradicting the edge-home property. A truncated Fano piece similarly gives all six edges of $K_4$. Simplicity forbids parallel triples. Edge-home and triangle connectivity then confine a nonempty tight rainbow component to one such piece.

Consequently each rainbow component contributes at least one unit of slack. Triangle components have disjoint edge supports, and all triangles of $H$ lie in those supports. Unused edges affect neither optimum. Summing slacks gives $q\le |D|-2\nu(G[U])-1$. For a single edge or triangle the upper bound on **total** slack is zero, so every nonempty triangle component is tight and fails the rainbow condition.

## Finite example

I ran `python3 check.py` with Python 3.13.5 and independently reconstructed the five remaining lines as $167,246,257,347,356$. Every nonempty residual family is intersecting. The original family and each single deletion have empty common intersection and admit two-point covers. Each double deletion leaves a common point. The full deletion leaves no line. All eight outputs agree. This tests a local numerical profile in a linear triple system. It gives neither a graph realization nor an exterior satisfying the boundary restrictions.
