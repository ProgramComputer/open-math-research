# Scope, earlier examples and search record

## The question

[Nicolas Gast and Dheeraj Narasimha, COLT 2025, PMLR 291, pp. 2326–2361](https://proceedings.mlr.press/v291/gast25a.html) give the fixed homogeneous model. See [Assumption 1 and Theorem 1, paper pp. 6–7](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=6). The [independent specification](review/spec-review.md) transcribes the bound, including its rounding term, and compares the operating hypotheses. The proceedings contain the claim. No proceedings DOI was found. The [preprint](https://arxiv.org/abs/2410.06307) first appeared on 8 October 2024.

The scheduler's decision is whether increasing the horizon in Algorithm 1 suffices to approach the best feasible average reward. The publication compares the algorithm to a stationary LP, then concludes optimality against the feasible benchmark. A large relaxation gap alone can invalidate the displayed inequality without demonstrating that the algorithm performs worse than another scheduler. The two comparisons are separate in this work. The example concerns a mathematical model. No deployment or measured operational benefit is claimed.

## Earlier obstructions

- [Hong, Xie, Chen and Wang](https://doi.org/10.1287/moor.2024.0678), [v4, Appendix B.2, p. 38](https://arxiv.org/pdf/2402.05689v4#page=38) and [the same authors, EC.5.1, p. ec11](https://arxiv.org/pdf/2405.17882v3#page=53) distinguish relaxation and policy comparisons. In their frozen and deterministically alternating constant-gap examples, passive paths from different states never overlap. The independent refresh example has a vanishing relaxation gap.
- [EDGE-Public, 25 November 2026, commit e0d6e46](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md), overview §§1 and 5, Part I.F and Part III, distinguishes action words from feedback and proves a positive-overlap gap to the relaxation on heterogeneous prefixes. The [reconstruction](../rmab-horizon/review/external-review.md) verifies this disproof of [Narasimha and Gast, Conjecture 1, (15)](https://arxiv.org/pdf/2511.08097v2#page=14). The feasible comparison in (17) there is conditional on the conjecture. We make no claim to refute a conditional implication by disproving its premise.
- The [earlier repository example](../rmab-horizon/README.md) uses identical arms at each population size but varies the recovery rate with that size. Its relaxation gap does not itself imply a loss against a feasible competitor. Here the fixed model gives both gaps, with a forced first control and an explicit comparator.

## Screening on 29 December 2026 UTC

[Issue #830](https://github.com/ProgramComputer/open-math-research/issues/830) records the initial eligibility assessment, benchmark, first test and stopping criterion. The [independent screen](review/spec-review.md) lists the proceedings history, web and GitHub queries, earlier examples and access limits. The initial direct X Latest search in Chrome returned no results for

~~~text
("LP-update" OR "restless bandits") (Gast OR Narasimha) (counterexample OR correction OR gap OR ergodicity)
~~~

Before submission I repeated the search with the following terms. GitHub issue searches excluded this repository. The code search used GitHub's index. All four GitHub searches returned empty lists. The last query was a direct Chrome check of X Latest, which displayed “No results”.

~~~text
"LP-update" "Gast" "counterexample"
"2410.06307" "gap"
"Gast" "restless bandits" "homogeneous"
"LP-update" "restless" "counterexample"
("2410.06307" OR "LP-update" OR "restless bandits") ("counterexample" OR "ergodicity" OR "relaxation gap" OR "erratum")
~~~

No earlier fixed-model separation between these feasible policies was found in this screen. Neither search service covers all public work. Private material, incomplete indexes and inaccessible reviews limit the search. This is not a claim of priority.
