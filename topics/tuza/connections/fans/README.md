# An independent triangle transversal with five available colors

**Partial theorem for [Tuza's conjecture](../../README.md).** Let $G$ be a finite simple graph with an independent set $S$ meeting every triangle. Let $H_2$ consist of the edges of $G-S$ whose endpoints have at least two common neighbors in $S$. Suppose that for each vertex $x$ outside $S$, at least one of the following holds.

- At most five neighbors of $x$ belong to $S$.
- At most three edges of $H_2$ meet $x$.

Then at most $2\nu(G)$ edges meet all triangles, where $\nu(G)$ is the largest number of pairwise edge-disjoint triangles. There is no bound on the size of $S$.

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for research, writing and the [independent agent-assisted review](review.md). The argument is on paper. The [local arithmetic check](independent/path_costs.py) is supplementary.

## What the fifth color changes

Each triangle has a unique vertex in $S$. Use it as the color of the opposite edge. A packing then becomes a partial proper edge coloring. If we buy both edges to the color vertex for every packed triangle, some other triangles can still escape. Changing several colors at the same time reveals when we can replace those edges and cover the remaining triangles.

[Jandhyala's Theorem 1.1](https://hexagonmath.org/pdf/2612.03499v1#page=2) has four in the first condition. Under the larger list bound, a path on four vertices can have two conflicts at **both** internal vertices. The proof couples two different choices of which vertices can pay for a missing edge. It applies the triangle-free subcubic independence bound and coordinates the choices over alternating paths and cycles.

1. [The coloring problem, recoloring rules and first bound](fans.md) give Theorem 1 for arbitrary lists and derive a sufficient condition with a possible path obstruction.
2. [Theorem 6 and Corollary 10](five.md) remove that obstruction and prove the mixed condition.
3. [Independent review](review.md) checks the translation, the graph arguments and the arithmetic. With Python 3.8 or later, run `python3 independent/path_costs.py` here. Expect 25 ordered profiles, five coincident profiles and four opposite states to pass.

The proof sometimes buys a spoke that was unused by the packing. Consequently it leaves [Jandhyala's gain question on p. 16](https://hexagonmath.org/pdf/2612.03499v1#page=16) open. It also leaves open unrestricted lists and the [general conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).

## Source check

See the [general source screen](../../eligibility.md) and [independent comparison with the statement on p. 382](review.md#scope-and-sources). On 26 December 2026 UTC we searched the web by Jandhyala, independent triangle transversal, five colors and partial list coloring. The [version used here](https://hexagonmath.org/pdf/2612.03499v1) describes the obstruction in §7. GitHub issue, repository and code searches for `"2612.03499"`, `"Jandhyala" "Tuza"` and `"Tuza" "conflict graph" "triangle"` gave no matching proof in the first ten results per search. The numeric identifier alone also matches unrelated material. X Latest in Chrome reported no results for `"2612.03499" OR ("Tuza" "Jandhyala")` and `"Tuza" ("independent set" OR "five colors" OR "triangle transversal" OR "list coloring")`. These checks have indexing limits and do not establish priority.
