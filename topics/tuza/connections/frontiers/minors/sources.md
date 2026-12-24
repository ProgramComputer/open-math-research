# Four-vertex separations and small cuts in the triangle adjacency graph

24 December 2026. ProgramComputer with OpenAI Codex assistance. Partial theorems only. [Independent agent-assisted review](review/review.md) passed. No Lean or Rocq verification, publication or priority claim. The general inequality remains open.

## Scope and scientific use

[Issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) records eligibility for Zsolt Tuza's question. In every finite simple graph, is the minimum number of edges hitting all triangles at most twice the maximum number of edge-disjoint triangles? The primary reference is [Tuza, Graphs and Combinatorics 6 (1990), 373–380](https://doi.org/10.1007/BF01787705). The repository's [source screen](https://github.com/ProgramComputer/open-math-research/blob/68a2386c6bd7c8e83ae609c933df6a03b27feac9/topics/tuza/eligibility.md) records the abstract's equivalent formulation and earlier 1984 attribution. The DOI, title, byline and pages were checked here through Crossref. The publisher page did not return the text here.

* [Four-vertex theorem](proof.md). Every proper order-four separation in an edge-minimal failure has on each side a tight restriction retaining all private edges and at most three common edges, with a triangle component beyond the usual four- and five-cliques. The proof identifies when the same common edges work on both sides, and a specific alternative that would require all four triangular restrictions on one side to be tight. Thus one can attach a graph known to satisfy the hereditary inequality and the usual equality classification to **any** graph satisfying the hereditary inequality along up to four vertices, provided the pieces include all edges in the overlap. This applies even when the two pieces have incompatible colorings.
* [Adjacency theorem](adjacency.md). A cut of at most four vertices in the graph on edges joined by triangles cannot separate a nonsingleton side all of whose tight restrictions have only four- and five-clique components. The deleted graph edges may have as many as eight endpoints. Adjacencies between surviving edges remain even if supplied by a deleted edge. This differs from the existing two-edge deletion bound and its four-contact analysis. No classification of all tight graphs is assumed.
* The new obstacle is absolute equality on a whole side. Two explicit numerical profiles below pass the local join calculations. A next useful question is whether a tight side in the exceptional four-clique pattern can realize all four triangle restrictions and their forced two-edge costs. A larger set of numerical profiles cannot decide this. The results do not cover unrestricted graphs with no such small cuts, or graphs where both sides have suitable nonclique tight restrictions.

## Prior work and directions of implication

* Four public Magicalliuning gists from 13 December 2026 report [order-three gluing and four-connectivity](https://gist.github.com/Magicalliuning/874397706aa4e75c3cc4d31d40d54ee6/92ce956f5faeb55e87d97b56911801bc98a745d4), [exact separator optimization, small interfaces and four-clique bounds](https://gist.github.com/Magicalliuning/52c614d8a1de25a51d64df55381426f2/6c56ea977b4fa46679ff6b19c44ebc175fb1685c), [the drop-one four-clique case](https://gist.github.com/Magicalliuning/dececc08ef5e7055f95bb3c47df203cf/8615aad68610c64a5dbbe609a8541bc9ea41661c), and [exclusion of sides with up to eight vertices](https://gist.github.com/Magicalliuning/7a9f8f2ea9b2912729457defb3cda235/0867d3b74ec7e6a8d32d852431dac2659932f5bf). I inspected the public summaries via the GitHub API, without rebuilding their Lean claims. No reported formal proof is imported. The new question concerns the structure of both sides regardless of side size, including the drop-two case. The exact separator identities below are credited as prior work.
* [Magicalliuning's two parity tests](https://gist.github.com/Magicalliuning/d0b70fbe66e9acaa0ff98b17666ddc9a/50ac5b1145a3cb828a2760c1cee4d6232ad728d3) give stable separation arguments. The [triangle deletion note](https://gist.github.com/Magicalliuning/21f61d3a80c42c70ef045371aff08c3b/580738962a0f93996533cb7e7c114aa569d7b1d7) recomputes the triangle components after deleting an entire triangle. The proof here treats retained adjacency in the second theorem, and ordinary vertex separators in the first.
* [Joret and Wood, Complete graph minors and the graph minor structure theorem, pp. 2–4](https://users.monash.edu/~davidwo/papers/CliqueMinors.pdf#page=2) describe clique-sums, including the option to delete edges in the identified clique. The graph minor structure theorem gives pieces almost embedded on surfaces with bounded additional parameters for a fixed excluded minor. It does not give adhesion four or a tightness classification for those pieces. Our implication goes from a given suitable decomposition to a bound for every subgraph. There is no minor-monotonicity assumption. In particular, a tree decomposition of adhesion at most four, rooted at one bag known to satisfy Tuza hereditarily, suffices when every other induced bag has the hereditary inequality and the stated tightness classification. Add bags in an order with parents first, keeping the union of their induced edge sets. By the connectedness of the bags containing each vertex, each new bag intersects the existing union exactly on its intersection with its parent. The parent already includes every common edge.
* The actual equality translation uses [Haxell, Narins and Szabó v3, Theorem 1.1, Definitions 1.3–1.6, pp. 2–5](https://arxiv.org/pdf/1401.0171v3#page=2) and the earlier derivation in the TUZA-1–26 synthesis credited in [the proof](proof.md#the-coloring-consequence). [Aharoni's inequality](https://doi.org/10.1007/s004930170001) applies to the triangle hypergraph only under the rainbow assumption. This does not assert that every graph satisfying Tuza has the usual equality cases.

## Exact boundary comparison and a limitation

Let $D_A,D_B$ be exclusive edge sets and $S$ the common edges, with no triangle meeting both exclusive sets. Write $p_i=\nu(D_i)$, $q_i(I)=\nu(D_i+I)-p_i$ and $t_i(I)=\tau(D_i+I)-2p_i$ for $I\subseteq S$. For $D_A+D_B+I$ use the same normalization, subtracting $p_A+p_B$ or twice that number, respectively. Then

$$
q(I)=\max_{J\subseteq I}\big(q_A(J)+q_B(I\setminus J)\big),
$$

$$
t(I)=\min_{J\subseteq I}\big(|I\setminus J|+t_A(J)+t_B(J)\big).
$$

For packing, split any solution between the two sides and assign triangles on common edges arbitrarily. Each common edge is used at most once. Conversely the two restricted packings are compatible. For covering, buy $I\setminus J$ and use the restricted covers for the upper bound. Conversely let $J$ be all common edges of $I$ omitted by an optimum. The private portions then cover the restricted sides.

The checker [obstruction.py](obstruction.py) uses a four-clique as the common graph. In each instance $q_i,t_i$ are numerical tables. Each increases by zero or one upon adding an edge. On every set containing a triangle, removing it decreases the packing number by at least one and the cover cost equals one plus the least cost after removing one of its edges. Every side satisfies $t_i\le2q_i$ on every subset. The join satisfies these same elementary conditions, except that $t(S)=2q(S)+1$ on the full set. In the first example $q(S)=1$, in the second $q(S)=2$.

In the second table let $a(I)$ indicate containment of an opposite pair, $b(I)$ containment of a full three-edge star, and $c(I)$ containment of either a triangle or a full star. Use

$$
q_A(I)=[I\ne\varnothing]+a(I),\quad t_A(I)=|I|-1-b(I),\quad
q_B(I)=t_B(I)=c(I)+[I=S].
$$

In particular on side $A$ the only tight sets of size at most three are triangles, and no set of size at most three is tight simultaneously on both sides. Thus the numerical conditions alone cannot guarantee a common small tight restriction or a triangle-free choice on each side. The [simultaneous boundary theorem](https://github.com/ProgramComputer/open-math-research/blob/68a2386c6bd7c8e83ae609c933df6a03b27feac9/topics/tuza/connections/duality/losses/joint.md) realizes such deletion losses, after subtracting from the full values, but leaves two additive constants unspecified. Nothing here gives graphs with these absolute offsets or a counterexample.

## Reproduction

Use Python 3.10 or later with assertions enabled. For the third command make the Python package `z3-solver` available. My run used Python 3.13 and the cached Z3 5.5.0. No build or download is needed here. From this directory run

```sh
python3 -B example.py
python3 -B obstruction.py
python3 -B verify_profiles.py
```

The first script enumerates edge-color traces on the four-cycle for both pieces of the example. It found three and six traces with no common trace. The second checks all 64 subsets in both numerical examples and reports normalized joins $(1,3)$ and $(2,5)$. The third checks the disjunction in the four-vertex theorem on each possible separator up to vertex permutations and each possible positive drop. All nine solver calls returned `unsat`. The constraints include the bound on disjoint packing gains, the shared cover comparison, the triangle identities and the negations of both conclusions. Each script ends with `PASS`. These are supplemental finite checks. The adjacency theorem and the graph interpretation are written arguments.

The supplementary command `python3 -B clique_facts.py` checks the finite facts of the adjacency argument. It tests all 64 restrictions of a four-clique and all 1,024 restrictions of a five-clique. It checks that each edge occurs in a minimum cover, that some maximum packing avoids each edge, that deleting a single edge leaves a nonclique support, and that retaining the full packing number in a subgraph with only the specified clique components requires the full clique. The final line was `PASS`.

The `exploration/` directory contains earlier exploratory models with the same Python and Z3 prerequisites. They are unnecessary for either proof. In that directory run `python3 -B states.py` for unrestricted numerical profiles, `python3 -B strict.py` to require strict inequality on one side, `python3 -B simultaneous.py` to prohibit common small tight sets, `python3 -B tf.py` to require strictness on triangle-free sets of size up to three, or `python3 -B weak.py` to impose strictness only away from a prescribed edge. The latter three return feasible drop-two tables. The explicit example and disjunction checker above supersede them.

## Search limits

On 24 December 2026, indexed web queries included `Tuza triangle packing conjecture minimum counterexample triangle separator 4-connected clique sum cuts 3 vertex graph connectivity Magicalliuning`, `"Tuza" "separating triangle" conjecture packing graph 4-connected "triangle"`, `graph minor vortex structure theorem clique sums packing triangle clique-sum 3 graph Wagner decomposition edge-disjoint triangles graph separator`, `site:gist.github.com Magicalliuning Tuza three-edge separator`, `site:github.com Tuza clique sum triangle separator 4-connected minimal counterexample`, `site:x.com Tuza Packing triangle separator counterexample 4-connected`, `site:github.com "Tuza" "clique-sum" "separator" 4-colorable packing K4` and `site:x.com "Tuza" "separator" triangle conjecture graph K4`. Follow-up queries included `site:x.com "Tuza" "triangle adjacency" "separator" clique K4 tight Liuning Peng`, `site:github.com "Tuza" "triangle adjacency" "separator" K4 "tight" edge coloring` and `site:gist.github.com/Magicalliuning "Tuza" triangle components "separator" rainbow graph edges cover packing tight "four" components`. Relevant materials are linked above. Direct GitHub CLI code and issue searches with `"Tuza" "separator" K4 "clique sum"` and `"triangle" "packing" "separator" "4-colorable" Tuza` returned no hits. Public gists were checked separately via the GitHub API. GitHub indexing is incomplete and X was searched through public web indexing only. These checks do not establish priority.

## Earlier coloring criterion

[S. Aparna Lakshmanan, Cs. Bujtás and Zs. Tuza (2012), Remark 1, Theorem 4 and Corollary 7](https://doi.org/10.1007/s00373-011-1048-8) identify the anti-Gallai graph and triangle-3-colorability, apply Aharoni’s theorem and cover four-colorable graphs. The [review](review/review.md) distinguishes the earlier bound from the later equality classification.
