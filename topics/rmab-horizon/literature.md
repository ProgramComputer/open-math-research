# Source, scope and prior work

Checked on 28 December 2026. [Issue #824](https://github.com/ProgramComputer/open-math-research/issues/824) records the target decision and the initial absorbing-state test. The final example adds strictly positive recovery and a positive passive square.

## The question

Dheeraj Narasimha and Nicolas Gast, [Model Predictive Control is almost Optimal for Heterogeneous Restless Multi-armed Bandits](https://doi.org/10.48550/arXiv.2511.08097). [Version 1](https://arxiv.org/pdf/2511.08097v1#page=7), 11 November 2025, already asks about the dependence of the horizon. We use [version 2](https://arxiv.org/abs/2511.08097v2), 1 September 2026, the latest version located. No subsequent version of record or correction was located.

[Conjecture 1, §4.1, p. 14](https://arxiv.org/pdf/2511.08097v2#page=14) asks whether the horizon in (15) can be chosen solely from the error tolerance, maximum state count, budget fraction and the pair of word length and overlap in (14). This is a uniform statement over instances. [Remark 4, p. 18](https://arxiv.org/pdf/2511.08097v2#page=18) separates the dependence permitted in Theorem 5 from the proposed restriction. The proof here tests the actual guarantee against the stationary relaxation. A failure of the deterministic estimate in Lemma 15 alone would not establish the result.

[Hong, Zhang, Xie, Chen and Wang, 29 September 2026, p. 2](https://arxiv.org/pdf/2609.38132v1#page=2) identify this dependence as an assumption behind the extension to weakly coupled control problems. The counterexample concerns the stated overlap test and benchmark. It does not challenge their independent bounds under other assumptions.

## Related settings

[Gast and Narasimha, COLT 2025, PMLR 291](https://proceedings.mlr.press/v291/gast25a.html) treat homogeneous arms. Their [equation (10)](https://raw.githubusercontent.com/mlresearch/v291/main/assets/gast25a/gast25a.pdf#page=6) uses related word products. We make no formal claim about that paper. The related examples with a frozen chain and deterministic flip in [Hong et al., EC.5.1](https://arxiv.org/pdf/2405.17882#page=53) have zero overlap for every word length. Here even the passive square is strictly positive. [Zhang, Hong and Wang, NeurIPS 2025, §4](https://papers.nips.cc/paper_files/paper/2025/file/832c9b595f2db0b6c1f4def491a877f8-Paper-Conference.pdf) instead control the mixing time under optimal single-arm feedback. In this family, feedback can keep every live arm live, while an arm in $D$ can need order $1/\delta$ steps to recover.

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

No prior resolution of this exact uniform guarantee was located. Platform coverage, indexing delays, changes of terminology and unpublished work limit this assessment.
