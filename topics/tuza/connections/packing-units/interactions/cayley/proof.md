# A spectral obstruction to the deletion test

24 December 2026. [Independent check](review.md). There is no Lean or Rocq proof. This family obstructs a proposed reduction, while satisfying Tuza’s inequality.

Let $H$ be the Cayley graph on $V=\mathbb F_2^{13}$ with the [listed generators](steps.txt). The [integer check](check.py) gives 312 distinct nonzero generators, no sum of two generators in the list, and least adjacency eigenvalue $-100$. Thus $H$ is a simple triangle-free 312-regular graph. Indeed a triangle would have three successive differences summing to zero. The characters $x\mapsto(-1)^{z\cdot x}$ form an orthogonal basis by pairing opposite signs for every nonzero difference of indices. Each has eigenvalue the sum of its values over the generators. The script evaluates all 8,192 sums.

We use Hoffman’s ratio bound, derived here for this graph. For background see Willem H. Haemers, [*Hoffman’s ratio bound*](https://arxiv.org/abs/2102.05529). For any nonempty independent set $A$ of density $p$, subtract its mean from its indicator and use the eigenvalue bound on the result. With normalized counting measure the squared norm of the centered indicator is $p(1-p)$ and the constant function has eigenvalue 312. Therefore

$$
0\ge 312p^2-100p(1-p),\qquad p\le 100/412<1/4.
$$

In fact every nonempty independent $A$ has $|N(A)|>3|A|$. Fix a maximum independent set $M$. Replace its points in the closed neighborhood of a translate of $A$ by that translate. The result remains independent. Thus the closed neighborhood meets $M$ at least $|A|$ times. Averaging over translations gives $|M|(|A|+|N(A)|)/|V|\ge |A|$, proving the claim.

## Why the reduction stalls

Replace each vertex by $m\ge1$ independent copies, replacing each edge by the complete bipartite graph between its two groups. Call this graph $B$. An independent set projects to an independent set, and its neighborhood consists of all copies of the projected neighbors. Hence the same strict expansion holds. Translating by one fixed generator gives a perfect matching of $H$, which lifts to one of $B$ by matching corresponding copies.

Form $G$ by adjoining a vertex $v$ adjacent to all of $B$. All triangles contain $v$, so every maximum packing corresponds to a perfect matching of $B$. Every packed triangle is exceptional because $G$ has no four-clique. Every owner has type 1 in the [deletion test](../expansion.md). Indeed all spokes are packed and every triangle uses two spokes. The graph $L$ is obtained by contracting the matching edges of $B$ and suppressing parallel edges. Each endpoint of a matched pair has $312m-1$ neighbors outside the pair. These two sets are disjoint by triangle-freeness. Thus the pair has at least $312m-1$ distinct neighboring pairs. Every component of $L$ consequently has more edges than vertices and more than four vertices.

Suppose the first deletion rule works with owners $S,T$. Choose one endpoint of each pair of $S$ whose spoke was not chosen. The resulting set $A$ is independent in $B$, since an edge joining two such endpoints would give a triangle missed by the prescribed payments. For the same reason $A$ has no neighbor outside the pairs of $S$ and $T$. Its neighborhood has size at most $|S|+2|T|\le 3|A|$, a contradiction. There is no type 3 owner for the second rule. Thus the test stalls for **every** maximum packing.

These graphs satisfy Tuza's inequality. Buying all spokes costs exactly twice the packing number, and one can omit the spokes at an independent set. The example rules out a general proof based only on these two deletion rules and the terminal criterion. The common-vertex case is covered by the [fan proof](../apex/overlap.md).

Run `python3 -B check.py` with Python 3.10 or later. Expect `8192 vertices, 312 neighbors, smallest eigenvalue -100` and `PASS`. The finite input certifies the entire family.
