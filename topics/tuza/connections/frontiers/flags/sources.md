# Sources and scope comparison

Search and reading date, 24 December 2026. This is a method review under the existing [Tuza eligibility gate](https://github.com/ProgramComputer/open-math-research/issues/343). The full integral claim remains open in the sources found. The extremal question in the present work is how much can be retained after passing from integral optima to densities or to the fractional packing relaxation.

## Fractional comparison

* [Krivelevich, 1995](https://www.math.tau.ac.il/~krivelev/2.pdf) establishes the two fractional comparisons. The relevant direction is an integral cover against twice the fractional packing.
* [Chapuy, DeVos, McDonald, Mohar and Scheide, SIAM J. Discrete Math. 28 (2014), 226–239](https://doi.org/10.1137/100803869), [arXiv:1012.0372v2, §2, pp. 6–9](https://arxiv.org/pdf/1012.0372v2#page=6). The publisher abstract and preprint have slightly different displayed finite corrections. Both give a saving of square-root order. In the proof of Theorem 2.3 the authors construct their conflict graph on edges of fractional cover weight exactly one half, with conflicts through a tight triangle. A separate cut estimate treats other edges. The remark after Lemma 2.2 explains why stronger independence bounds alone do not improve the resulting comparison. Their example immediately after the proof adds an apex to a triangle-free Ramsey graph, and gives an upper example of order $\sqrt{x\log x}$. The proposed extension uses their conflict idea on a larger set of weights, after applying a cut and charging the cost of exceptions to a ranked-weight budget.
* [Liu and Zeng, arXiv:2610.15539v1](https://arxiv.org/pdf/2610.15539v1#page=3), Lemma 2.4 and §3 Case 1. The paper handles an edge-count condition in simple graphs and shows a strict consequence when $\nu\ge 10^{-5}n^2$ at large order. Its comparison of the top $t$ weights with the next $t$ weights is used and reproved here, including the extension to parallel copies. Their Lemma 2.4 selects one pair of classes, giving a saving cubic in the complementary density. The proposed simultaneous pairing has a separate treatment of the unassigned vertices.
* [Ajtai, Komlós and Szemerédi's Ramsey upper bound as recorded in Kim, pp. 1–2](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf#page=1), [Shearer, Discrete Mathematics 46 (1983), 83–87](https://doi.org/10.1016/0012-365X(83)90273-X), [Kim, Random Structures & Algorithms 7 (1995), 173–207](https://doi.org/10.1002/rsa.3240070302). The exact estimates used are Kim's Theorem 1.1 and equation (1) in the linked author text. The latter records the upper bound of Shearer. The publisher abstract of Shearer also gives a direct independence estimate in terms of average degree. Crossref metadata checked for these last two DOIs, the Chapuy et al. paper and Tuza's 1990 article.
* [Sergey Norin and Yue Ru Sun, arXiv:1602.04370v1, pp. 2–4](https://arxiv.org/pdf/1602.04370v1#page=2) explain the link from flag methods to dependent random partitions. They estimate bipartization plus a triangle-independent set by $n^2/4$. The present estimate depends instead on the number of edges *outside* that set and uses a cover that need not be the complement of a cut. [Gregory Puleo](https://arxiv.org/abs/1705.04745) studies large examples for the related extremal questions. [Liu and Zeng, arXiv:2608.15561v1](https://arxiv.org/abs/2608.15561v1) concern the minimum of a sum given edge count. [Juan Pablo Traverso Gianini, December 2026, v1.0](https://doi.org/10.5281/zenodo.24883965) concerns marked conflicts and fractional packing with a cap, as described in the [alphaXiv text](https://www.alphaxiv.org/abs/2612.robust-norin-sun-marked-graphs?utm_source=alphaxiv-mcp&utm_medium=mcp). No direct overlap with the ranked Ramsey bound was found.
* [Baron and Kahn](https://arxiv.org/abs/1408.4870) allow the positive density in their near-tight examples to depend on the desired ratio. A density-dependent saving does not contradict those examples.

## Rooted sampling

* [Razborov, Flag algebras](https://people.cs.uchicago.edu/~razborov/files/flag.pdf) and the Norin–Sun paper motivate keeping track of the normalization of a rooted sample. The finite collision estimate in the note is just a union bound. No asymptotic product identity is asserted as an exact finite identity.
* [TUZA-19, batched normalization, 15 November 2026](https://github.com/pappa211/ai-math-experiments/blob/4b02313337a0d95f3da9c6a99cbd991f50f821c0/problems/TUZA-19/notes/root_batched_universal_tf_nonwke.md) already uses near-quadratic amplification via Behrend and Erdős–Frankl–Rödl. [Magicalliuning, 12 December 2026, §§1–4](https://gist.github.com/Magicalliuning/711a942bbf1b7dd3192f7d9d9dfae4ee/792f5a28046f6ccc610db2b90a567ae73121d906) supplies the noncommutative group and central identity. The note's cubic-surface restriction has diameter three and a power-saving test at exponent $5/3$. The present product-group version uses independent cyclic slopes and sparse perturbation. It changes the group and loses the condition on the cubic surface. Neither earlier reduction is a proof of Tuza.
* The [2026 reported general estimate](https://arxiv.org/abs/2612.12882) is above two. The repository's [review of Shi's stronger reported estimate](https://github.com/ProgramComputer/open-math-research/blob/research/topics/tuza/external/shi-41/README.md) likewise does not give two. The methods in this folder concern a different comparison.

## Searches

Representative indexed web queries, including searches under formulations without the conjecture name

```text
"Tuza" "flag algebras" triangle packing covering asymptotic
finite graph flag algebras small graphs exact inequalities sums of squares Razborov stability
local optimality triangle cover matching hypergraph high girth integrality gap local search set packing
triangle covering integral tau(n) asymptotic implication Ruzsa Szemeredi triangle packing conjecture Tuza
"Tuza" "Ruzsa-Szemerédi" conjecture k packing asymptotic gap triangles covering
"Tuza" conjecture triangle packing minimum codegree "edge" every edge in linear triangles
"Tuza" "dense" Baron Kahn asymptotically tight strict inequality dependent density or close to factor 2 triangle cover
"Packing Triangles in Weighted Graphs" logarithmic factor gap improvement 2026 Tuza
triangle transversal fractional triangle packing upper bound logarithmic factor Chapuy 2026
"Tuza" "Ramsey" "Chapuy" triangle transversal asymptotically tight 2026 2025 new bound fractional logarithmic factor
triangle free graph independent set explicit Shearer 1983 bound lecture notes triangle-free Ramsey n log n direct proof
Norin Sun Question 8 triangle-independent edges tau2 tau1 Puleo additive gap
site:github.com Tuza triangle conjecture packing flag algebra
site:github.com "Tuza" "local" packing cover obstruction
site:github.com Tuza conjecture packing covering "Cayley" "diameter two" density regular
site:gist.github.com "Tuza" "Cayley" "diameter two" Heisenberg slope regular graph
site:github.com "Tuza" "Liu" "Zeng" triangle-independent matching classes triangle cover fractional improvement β
site:github.com "Tuza" "Chapuy" "Ramsey" triangle fractional packing log optimum
site:github.com "Tuza" fractional packing "logarithmic" Ramsey additive
site:x.com Tuza triangle packing flags conjecture proof
site:x.com "Tuza" "Cayley" conjecture triangles regular
site:x.com "Tuza" "Liu" "Zeng" fractional triangles
site:x.com "Tuza" "Chapuy" "Ramsey" logarithm
site:x.com "triangle packing" "Tuza" "fractional" "logarithmic"
```

Read-only GitHub CLI searches included

```sh
gh search issues '"Tuza" "Chapuy" "Ramsey"' --limit 8 --json url,title
gh search issues '"Tuza" "logarithmic" "fractional" "packing"' --limit 8 --json url,title
gh search issues '"Tuza" "fractional" "triangle-independent"' --limit 8 --json url,title
gh search code '"Tuza" "Chapuy" "Ramsey"' --limit 5 --json url
gh search code '"Tuza" "Liu" "Zeng" "fractional"' --limit 10 --json url
gh search code 'Tuza Chapuy' --limit 10 --json url
```

These narrow GitHub CLI queries returned no matches. Broader indexed searches returned the cited prior reductions. X coverage was via indexing and did not identify a matching result. Unindexed posts, recent manuscripts, nondefault GitHub branches, private work and gists can be missed. Two alphaXiv literature searches covered the density and Ramsey branches, first with Tuza, triangle-independent, fractional triangle packing, flag algebras and Ruzsa–Szemerédi, then with Tuza, fractional triangle packing, Chapuy, Krivelevich, triangle cover and Ramsey. Neither located the claimed additive improvement. This is a bounded screening record, not a novelty assertion.
