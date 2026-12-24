# Which pairs of losses can a boundary realize?

**Reviewed research result, 24 December 2026.** Deleting prescribed boundary edges changes two optima, the minimum size of a triangle edge cover and the maximum number of edge-disjoint triangles. We characterize their simultaneous changes in a single graph. An unknown additive constant for each optimum remains. Those constants matter to [Tuza’s conjecture](https://link.springer.com/article/10.1007/BF01787705#Abs1), which remains open.

**Formal verification — ⬜ None.** The [independent agent-assisted review](review.md) checked the mathematics and reconstructed the finite tests. No priority claim. ProgramComputer used OpenAI Codex for the arguments, implementation, review and exposition.

1. The [local induction criterion](boundary.md) gives the worst deficit for an arbitrary prescribed set of vertices. Its cover selector is used below.
2. The [joint realization theorem](joint.md) gives necessary and sufficient conditions on the changes in both optima. The construction can have arbitrarily high minimum edge codegree and vertex connectivity. It transfers the hereditary inequality from the boundary.
3. The [numerical obstruction](obstruction.md) determines the exact limit of induction using the full loss tables together with the separate exterior inequalities. For one terminal with nine neighbors the numerical inequality fails by one although every proper deletion of the 23 local edges passes. **This does not produce a counterexample graph.** The realizing graph may require larger exterior slack.

The missing step is to bound the slack of every realization, even when all that is known about its exterior is the boundary and these two functions. See [sources and comparisons](sources.md), [the research map](../../README.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

## Reproduce the exact checks

Use Python 3.10 or later with assertions enabled and a C++17 compiler. Run in this directory.

```sh
python3 -B jointcheck.py
python3 -B localcheck.py
c++ -std=c++17 -O3 termcheck/alllocal.cpp -o /tmp/tuza-loss-local
/tmp/tuza-loss-local
c++ -std=c++17 -O3 termcheck/split.cpp -o /tmp/tuza-loss-split
/tmp/tuza-loss-split
```

The first two scripts check 312 traces of 78 graphs and the 199 matchings of the 14-edge link. The independent programs check all 8,388,607 proper local deletions and 247,104 six-vertex instances of the gluing formulas. The [review](review.md) records the additional numerical optimizations, which are optional and require separate dependencies.
