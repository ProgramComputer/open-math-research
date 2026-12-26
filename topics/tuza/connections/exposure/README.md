# Deleting a triangle in a minimal strict failure

**Reviewed partial theorems, 26 December 2026 UTC.** Let $\nu$ count a maximum packing of edge-disjoint triangles and $\tau$ the fewest edges meeting all triangles. Suppose a finite simple graph $G$ violates [Tuza's inequality](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2), $\tau(G)\le2\nu(G)$, but every proper edge restriction satisfies it. We do not know whether any such graph exists.

When we delete the three edges of a triangle, recompute the triangles. Two surviving triangles are in the same component if a chain of triangles joins them with consecutive ones sharing an edge. A triangle is **fully exposed** in $G$ if, for each of its edges, some maximum packing of $G$ avoids that edge and covers its two other edges. The three packings may differ.

* [Every triangle](components.md) leaves at most three components, counting each edge on no surviving triangle separately.
* [Every component with a triangle](full.md#3-classification-in-the-absence-of-a-fully-exposed-triangle) contains a triangle fully exposed in the original graph.
* [One can choose a fully exposed triangle](full.md#4-a-fully-exposed-triangle-with-one-positive-residual-component) leaving a single component of triangles and [at most one additional edge](full.md#5-how-many-isolated-edges).

The first proof uses the supports of pairs of edges on the deleted triangle's books. The second proof follows a cycle of packing changes. A rule of Liuning Peng prevents the last change from closing the cycle unless a fully exposed triangle appears. Choosing a smallest component localizes the result. See the [source comparison](sources.md). The remaining question is whether the simultaneous path conditions can be promoted to a cover or a larger packing even in this reduced setting.

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the proofs and open agent-assisted reviews. The [initial component review](review.md) proposed the count including isolated edges. A [second reviewer](extension-review.md) checked the strengthened proof. The [exposure review](full-review.md) checks the cycle argument and the choice of the deleted triangle. The results rely on the written arguments. No priority claim.

## Local comparisons

With Python 3.10 or later and assertions enabled, run the [finite check](check.py) in this directory.

~~~sh
python3 -B check.py
~~~

Expect `Five pairs, six pairs, ordered closing configurations (9, 12, 120)`. The first two counts reproduce the support test in the additional review, using at most two copies per tip type. The last count checks the adjacent tips at the end of the cycle over ordered triples of faces on five available vertices. These checks supplement the proofs for arbitrary graphs.
