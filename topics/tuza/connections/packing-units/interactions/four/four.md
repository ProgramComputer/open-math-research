# Four exceptional owners

Reviewed partial theorem, 24 December 2026. See the [independent review](../four-review/review.md). Use the packing units, page types and local lemma of [the forest argument](../forest/forest.md).

**Theorem.** If some maximum packing has at most four exceptional owners, then $\tau(G)\le 2\nu(G)$.

The case of at most three follows from the [demand test](../cycle.md). Suppose now that there are exactly four. Let $D$ be the union of their edge sets and $R=G-D$. Buy minimum covers in every unit at a total cost at most twice the number of ordinary owners. We are free to specify these covers.

If two units share an edge, prescribe it to both covers. This saves one payment. Pay all three edges of any exceptional owner. For the remaining three use the demand test relative to the same $R$. Indeed the packing remaining after removing that owner's edges is still maximum, since it can be extended by that owner. Every unit persists, and an exceptional owner cannot become ordinary since the removed edges are absent. The demand test applies with the chosen covers. Including the duplicate saving we used at most eight extra payments.

We can therefore suppose the units edge-disjoint. If the four exceptional owners share a vertex, [the fan theorem](../apex/overlap.md) applies. If their intersection graph is a pseudoforest, apply the demand test. The remaining intersection graphs are the complete graph on four vertices or that graph less an edge. Each of the four owners has three vertices. Any two meet in at most one vertex. With no point on three owners each pairwise intersection thus requires its own point. With a point on three owners the fourth meets two or three of those at separate points, since it does not contain the first point. Up to relabeling these are exactly the following templates.

| Shape | Four packed triangles |
|---|---|
| Five separate intersections | 012, 034, 135, 246 |
| Six separate intersections | 012, 034, 135, 245 |
| Three through 0, fourth meeting all three | 012, 034, 056, 135 |
| Three through 0, fourth meeting two | 012, 034, 056, 137 |

## Finite problem

Let $S$ be the union of the four vertex sets. Enumerate every graph $B$ on $S$ disjoint in edges from $D$, so the induced remainder $R[S]$ occurs. Do this **before** buying the unit covers. In particular $B$ need not be triangle-free. For each owner examine vertices of $S$ off that owner with two or three neighbors on it in $B$. These give internal pages.

1. With no internal pages allow all three types. For type 2 allow any one mandatory base.
2. If one or more vertices have two neighbors and none has three, only type 2 on that pair is possible, and all such pairs must agree.
3. If a vertex has three neighbors it must be the only vertex with at least two. Only type 3 is possible.
4. For type 3 discard any choice for which the local packing lemma fails. For each adjacent owner, the cross edges in $B$ must touch at most one endpoint on the type 3 side.

These conditions follow from the [tip lemma](../../path.md) and local lemma, even when a tip might lie outside $S$. The test allows superfluous assignments. It includes every actual one.

Buy one mandatory edge for every type 2 owner. For each type 3 owner choose an edge on that owner and its opposite to the tip. This costs two per such owner. With the remaining budget out of eight, seek edges of $D$ covering all triangles of $D\cup B$ using at least two edges of $D$, including the owners themselves. These payments suffice. Any triangle meeting $D$ in exactly one edge is a page, and any triangle meeting $D$ in at least two edges has all its vertices in $S$. A type 1 owner has no pages.

The [checker](verify.cpp) tries all choices at the type 3 owners. It ignores any benefit of the opposite edges for the remaining cover. On an unmet triangle it branches on every edge of that triangle in $D$, decreasing the remaining budget by one. Success at any branch suffices.

There is one further choice. Each type 3 owner has a tip joined to it by three edges in $R$. At least one of those three edges is packed, since otherwise the owner would belong to a four-clique unit. Pick one such edge and request that its unit cover include it. Each unit admits a minimum cover containing any one specified edge. For the requesting owner it now suffices to pay just the opposite edge of that owner. The prescribed edge meets two of the three pages and the payment meets the owner and the last page.

After trying the direct construction the checker looks for one type 3 owner for which this works for **each** of the three possible prescriptions. It can use a different completion for each. This establishes the following counts, with columns for the first successful test.

| Template | Assignments | Direct | One request | Remaining |
|---|---:|---:|---:|---:|
| Five separate intersections | 37,868 | 37,864 | 4 | 0 |
| Six separate intersections | 3,524 | 3,524 | 0 | 0 |
| Fourth meeting three | 59,069 | 58,963 | 104 | 2 |
| Fourth meeting two | 1,255,662 | 1,255,350 | 312 | 0 |

## Two requests

In the last two assignments every owner has type 3. The graph $B$ consists of edges $16,23,45$ or $14,25,36$. Fix one request at each owner. A single unit cannot receive all four requests. Its intersection with $S$ is a clique of $B$ and hence a singleton or a pair if nonempty. Neither a vertex nor any of the three edges of $B$ meets all four owners.

For each pair of owners the checker tries all nine choices of the two prescriptions together. Exactly one choice per pair fails to find a completion. At any one owner the bad edges for its three possible partners are all different. The script verifies this by checking that none of the twelve edges of $D$ is used twice among the six failing choices.

Thus for the four fixed requests the bad pairs form a matching. Select an owner in a smallest nonempty group requesting the same unit. It has at least two potential partners outside its group. At most one is bad. Use a good pair and prescribe the two edges in their distinct units. The corresponding completion meets the budget. This proves the theorem.

## A direct check of the last two cases

The independent reviewer observed that neither assignment can arise. The type 3 tip $t$ of $012$ lies outside $S$ because $B$ is a matching. Keep $135$ and replace $012,034,056$ by $014,025,036,12t$ for the matching $14,25,36$. For $16,23,45$ use $016,023,045,12t$. The four new triangles are edge-disjoint. Each unit meets $S$ in a clique of $B$, so sees at most one matching edge. It sees at most one of $1t,2t$ since $12$ is absent from $R$. If both kinds of edge occur in a unit, they meet since the unit has at most two vertices of $S$. Repack the edge-disjoint units separately avoiding at most two incident edges in each, as in the local lemma. This increases the packing by one, a contradiction.

## Reproduce

Use Clang or GCC with C++17 and assertions enabled. In this directory run

```sh
c++ -std=c++17 -O3 verify.cpp -o /tmp/tuza-four
/tmp/tuza-four
```

Expect [these counts](verify.log) followed by `PASS`. They describe assignments in the finite relaxation. No claim that all such assignments are realizable in graphs is needed.

An earlier version also allowed type 3 in the presence of a vertex with exactly two neighbors on an owner. It checked 1,550,418 assignments. The independent reviewer identified this unnecessary relaxation. The corrected test checks 1,356,123 assignments and agrees with the separate implementation. Both versions leave the same two cases for the last step.

## Status and scope

The question and primary references are in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) and the [source comparison](../forest/checks.md). On 24 December 2026 the additional searches included “four prescribed triangles”, “packing covering K4 K5”, “exceptional triangles forest”, “classified”, “apex”, “packing transversal” and “four restoration” with Tuza, including indexed GitHub and X pages. The [terminal parity note](https://gist.github.com/Magicalliuning/e816764b9932965a35a77b16e3cb117b/b45209425a838b133a74bd9b9511257d0706bca9) and the work on prescribed pairs use different hypotheses. We found no resolution of the general conjecture. Search indexing, especially of recent posts, is incomplete. No priority claim is made.
