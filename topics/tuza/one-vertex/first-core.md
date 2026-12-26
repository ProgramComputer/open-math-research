# A necessary core after deleting any triangle

Consequence of [the reduction one below equality](bipartite-core.md) for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No priority or formal verification claim.

## 1. The obstruction in every first failure

We use the notation and joint assertion of the reduction. A [first failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L146-L151) is a graph without isolated vertices that violates the assertion and has as few edges as possible among the failing subgraphs of the given graph. In particular $r$ is the maximum rank of edge-disjoint four-cliques and five-cliques, valued at one and two respectively. Call a triangle component exceptional if $\tau=2\nu-1$, $r\le\nu-2$, and it is not a five-wheel.

**Theorem 1.** Let $H$ be a first failure of the joint assertion and $T$ any triangle of $H$. Then $R=H-E(T)$ has one triangle component and it is exceptional. In particular $R$ contains an exceptional subgraph of triangle packing number at least three with a nonbipartite link at every vertex.

This uses [Shi's near-triangle theorem and proof](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2491-L2574) as an input, together with [Lemma 2.1 there](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L167-L212). We use only the cited statements and local arguments. No claim is made here about other results in that manuscript.

**Proof.** By Shi, $R$ has just one triangle component, is near-tight and has no unavoidable edge. No two-edge deletion leaves it classified. Also every four-clique or five-clique of $R$ has at least two exposed edges in $R$, meaning edges on triangles outside that clique. Indeed in $H$ the unexposed edges of such a clique form a matching. At most one clique vertex is in $T$ and any exposure added on restoring $T$ must touch that vertex. Among three clique vertices outside $T$ at least two edges must already be exposed in $R$.

If $r(R)=\nu(R)-1$, the list at the start of Lemma 5 of [the reduction](bipartite-core.md) applies. The first two shapes have an attached unit with only one exposed edge. The third is a five-clique missing an edge. Delete two edges incident with one tip of the missing edge, leaving a four-clique with a pendant edge on the triangle support before deletion. This would leave a classified graph, also impossible.

The component cannot be a five-wheel. Every rim edge belongs to just one triangle of $R$, whereas every edge has multiplicity at least two in $H$. Thus every rim edge would have to touch a vertex of $T$. Those vertices are independent in $R$. No independent set covers an odd cycle.

This proves exceptionality. Every subgraph of $R$ satisfies the joint assertion by minimality of $H$. Section 6 of the reduction gives an exceptional subgraph with all links nonbipartite. It cannot have packing number two by [Lemma 2 of the elimination proof](near-elimination.md), since then its rank would be zero and it would be four-clique-free. $\square$

## 2. One edge before a vertex order

**Corollary 2.** Suppose a graph $G$ admits the following operations.

1. Delete at most one arbitrary edge.
2. Successively delete vertices whose current links are bipartite, stopping when each remaining triangle component has packing number at most two.

Then $\tau(G)\le2\nu(G)$ with equality precisely when $G$ is classified.

**Proof.** Suppose a first failure $H$ occurs in $G$. If the designated edge belongs to $H$, choose a triangle of $H$ through that edge, possible by Shi's multiplicity bound. Otherwise take any triangle of $H$. After the initial edge deletion the graph still contains the subgraph from Theorem 1. Its vertices cannot be deleted by the second operation, by considering the first such deletion. Thus one final triangle component has packing number at least three, a contradiction. The converse equality claim follows by additivity on the classified components. $\square$

For example, the deleted edge may join two centers whose links become bipartite after each center loses the other. Delete both centers next. This includes [the adjacent-pair ordering](pair-elimination.md), while the single-edge condition itself does not require that either endpoint be deleted first. The proof also permits a final graph with many triangle components, including arbitrary four-cliques and five-cliques as components.

There is a variant allowing a prescribed triangle of edges to be deleted initially when one knows that every first failure retained inside $G$ contains that triangle or uses at most one of its edges. No unconditional test with three initial edge deletions is asserted.
