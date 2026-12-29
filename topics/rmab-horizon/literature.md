# Source, scope and prior work

Initial search on 28 December 2026. Attribution corrected on 29 December 2026 UTC. [Issue #824](https://github.com/ProgramComputer/open-math-research/issues/824) records the target decision and the initial absorbing-state test. The final example adds strictly positive recovery and a positive passive square.

## The question

Dheeraj Narasimha and Nicolas Gast, [Model Predictive Control is almost Optimal for Heterogeneous Restless Multi-armed Bandits](https://doi.org/10.48550/arXiv.2511.08097). [Version 1, §4.1, Conjecture 1, p. 9](https://arxiv.org/pdf/2511.08097v1#page=9), 11 November 2025, already asks about the dependence of the horizon. We use [version 2](https://arxiv.org/abs/2511.08097v2), 1 September 2026, the latest version located. No subsequent version of record or correction was located.

[Conjecture 1, §4.1, p. 14](https://arxiv.org/pdf/2511.08097v2#page=14) asks whether the horizon in (15) can be chosen solely from the error tolerance, maximum state count, budget fraction and the pair of word length and overlap in (14). This is a uniform statement over instances. [Remark 4, p. 18](https://arxiv.org/pdf/2511.08097v2#page=18) separates the dependence permitted in Theorem 5 from the proposed restriction. The proof here tests the actual guarantee against the stationary relaxation. A failure of the deterministic estimate in Lemma 15 alone would not establish the result.

[Hong, Zhang, Xie, Chen and Wang, 29 September 2026, p. 2](https://arxiv.org/pdf/2609.38132v1#page=2) identify this dependence as an assumption behind the extension to weakly coupled control problems. The counterexample concerns the stated overlap test and benchmark. It does not challenge their independent bounds under other assumptions.

## Earlier disproof

**Correction, 29 December 2026 UTC.** Our original search missed [EDGE-Public, *Synchronization, relaxation gaps, and uniform planning horizons in heterogeneous restless bandits*](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md). The manuscript is dated 25 November 2026. The [source commit](https://github.com/LUOLINGc325/EDGE-Public/commit/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f) is dated 26 November UTC. We credit the project as no individual byline appears in the manuscript. The [independent agent-assisted review](review/external-review.md) checked the negative results against the source definitions. The earlier paper supplies a written proof. It makes no claim of Lean verification.

The overview, §5, explicitly disproves the uniform guarantee in (15). In Part III, Theorems 4.1 and 6.2 apply to one fixed sequence of heterogeneous arms. For each prefix of length divisible by four, the instance has strictly positive kernels, at most three states per arm, budget fraction $1/4$, exact overlap $\rho_2=1/2$ and a normalized multiplier of norm one. Along prefixes with $4\mid N$, the stationary relaxation tends to $1/4$ and the optimum under the hard budget tends to $1/8$. This gap rules out a population-independent horizon for any fixed tolerance below $1/8$. The earlier manuscript also treats the deterministic residual separately.

The [review's application to (21)](review/external-review.md#application-to-the-exact-published-bounds) uses the same bound for every policy. At tolerance $1/16$ the segment length is $352$, and the right side of the claimed gap estimate tends to $1/16$. This additional consequence is our reviewer's deduction. Both comparisons concern the relaxation. The difference between two feasible policies in (17) requires separate evidence.

The repository's construction uses a different transition table, identical arms within each population, budget fraction $1/2$ and a zero multiplier. The passive two-step kernel is strictly positive. The recovery probability varies with the population. Corollary 6 uses the same fair-label estimate and reservation policy as EDGE-Public, Part III, §2, Lemma 3.1 and §6.1. Its limit of $1/2$ applies to the original reward table. The [Lean theorem](lean/BResolution.lean) verifies this construction and the simultaneous contradictions, with the [scope recorded separately](verification.md#statement-and-scope). We make no first-discovery claim.

## Related settings

[Gast and Narasimha, COLT 2025, PMLR 291](https://proceedings.mlr.press/v291/gast25a.html) treat homogeneous arms. Their [equation (10)](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=6) uses related word products. Our three-state construction changes with $N$. [Issue #830](https://github.com/ProgramComputer/open-math-research/issues/830) treats the separate question of a single fixed model and the comparison with a feasible scheduler.

The related examples with a frozen chain and deterministic flip in [Hong et al., EC.5.1](https://arxiv.org/pdf/2405.17882v3#page=53) have zero overlap for every word length. The flip already appears in [Hong, Xie, Chen and Wang, Appendix C, p. 23 of v1](https://arxiv.org/pdf/2402.05689v1#page=23), [published version](https://doi.org/10.1287/moor.2024.0678). [Zhang, Hong and Wang, NeurIPS 2025, §4](https://papers.nips.cc/paper_files/paper/2025/file/832c9b595f2db0b6c1f4def491a877f8-Paper-Conference.pdf) instead control the mixing time under optimal single-arm feedback. In this family, feedback can keep every live arm live, while an arm in $D$ can need order $1/\delta$ steps to recover.

## Searches and limitations

The initial and follow-up searches covered arXiv, alphaXiv, indexed web results, DBLP, HAL, Crossref and the [OpenAlex citation list](https://api.openalex.org/works?filter=cites:W4416190247). We checked the exact title, author names, identifier, and combinations of the following terms.

~~~text
heterogeneous restless conjecture LP update horizon
Narasimha Gast Conjecture 1 counterexample
LP-update restless bandits ergodicity correction
restless bandits stationary LP gap absorbing state
weakly coupled MDP horizon fixed action sequence
restless bandit relaxation gap asymptotic nonvanishing homogeneous
~~~

GitHub searches covered issues, repositories and code. We checked the [homogeneous predecessor's repository](https://github.com/ngast/paper_banditMPC_colt2025). Repeated searches included

~~~text
"2511.08097" "counterexample"
"Narasimha" "Gast" "LP-update"
"restless bandits" "uniform horizon"
"restless" "Conjecture 1" "Gast" "ergodicity"
"weakly coupled" "fixed-word overlap"
~~~

The identifier alone led to indexing or bibliography entries. The fourth issue query also matched unrelated issues numbered 1. Direct X Latest searches in Chrome displayed explicit no-results pages for both queries below.

~~~text
("2511.08097" OR "LP-update" OR "restless bandits") (Narasimha OR Gast) (horizon OR counterexample OR conjecture)
"2511.08097" OR ("LP-update" "restless" (Gast OR Narasimha))
~~~

The negative search result recorded on 28 December is superseded by the [earlier disproof](#earlier-disproof). The search terms and platform limits above describe that original screening only.
