# The decreasing-step subgradient conjecture

This independent literature check supplements [issue #675](https://github.com/ProgramComputer/open-math-research/issues/675). On 24 December 2026, I found no external proof or counterexample to the exact last-iterate inequality. The search has coverage limits and does not establish priority.

## Statement and provenance

Baptiste Goujaud, Adrien Taylor and Aymeric Dieuleveut posed the question in [*Optimal first-order methods for convex functions with a quadratic upper bound*](https://doi.org/10.48550/arXiv.2205.15033), v1, 30 May 2022. See [§1, (1) and Definition 1.1, pp. 1–2](https://arxiv.org/pdf/2205.15033v1#page=1) and [Appendix A.3, Algorithm 6 and Conjecture A.3, (26)–(29), p. 18](https://arxiv.org/pdf/2205.15033v1#page=18).

Let $L>0$. Let $f:\mathbb R^d\to\mathbb R$ be closed, proper and convex, with nonempty minimizer set $X_{\ast}$ and minimum $f_{\ast}$. Assume $f(x)-f_{\ast}\le (L/2)d(x,X_{\ast})^2$ everywhere, using Euclidean distance. For every initial point and every choice of subgradients, set

$$
u_0=1,\qquad u_{k+1}=\frac{u_k}{2}+\sqrt{\frac{u_k^2}{4}+2},\qquad
g_k\in\partial f(x_k),\qquad x_{k+1}=x_k-\frac{g_k}{L u_{k+1}}.
$$

Does the following hold at every horizon $n$?

$$
f(x_n)-f_{\ast}\le \frac{L}{2u_n}d(x_0,X_{\ast})^2.
$$

The preprint calls (26) a lower bound in prose. Its displayed sign gives the upper bound above. Goujaud's [2024 doctoral thesis](https://doi.org/10.70675/91b62074za88dz4057z9bc3z31135a9b35ed), HAL tel-04746799v1, deposited 21 October 2024, removes that ambiguity. [Algorithm 14 and Conjecture 6.A.3, printed p. 146, PDF p. 155](https://theses.hal.science/tel-04746799/document#page=155) repeat the update and the upper inequality (6.26). Figure 6.1 provides numerical evidence. [Taylor's publications](https://adrientaylor.github.io/publications/) list the joint paper as a preprint. I found no journal or proceedings version of that paper.

## Value and proof boundary

The authors' Huber example in Appendix A.3 gives a matching lower bound since $u_{k+1}-u_k=2/u_{k+1}$. Theorem 2.1 controls an average. Theorem 2.2 shows why control of the final step matters. A full proof would certify a sharp error tolerance for the point actually returned, using one subgradient per step and no prescribed horizon. For initial radius at most $R$, the first $n$ with $LR^2/(2u_n)\le\varepsilon$ would give a sufficient iteration count. This is a mathematical guarantee for a specific schedule. It implies neither a measured speedup nor optimality across algorithms.

The [Python](https://github.com/PerformanceEstimation/PEPit/blob/5a061a1b2dbe450b6bac42e2442942748f3b1f32/PEPit/examples/unconstrained_convex_minimization/gradient_descent_qg_convex_decreasing.py#L47-L144) and [Julia](https://github.com/PerformanceEstimation/PEPit.jl/blob/8872bc7bd2753b8b20d58c9d315e74f1f2d3fd53/examples/unconstrained_convex_minimization/gradient_descent_qg_convex_decreasing.jl) PEPit examples both label the constant conjectural. Maintainers can compare the bound against their six-step benchmark of approximately 0.105547 at unit radius and $L=1$. Further agreement at isolated horizons would leave the question open.

A useful test is to combine the necessary support inequalities (8)–(9) in [§2.4, p. 6](https://arxiv.org/pdf/2205.15033v1#page=6) with squared distances and comparisons between consecutive iterates. Seek nonnegative weights valid for every horizon. Stop this approach if only numerical tables result. A strict numerical violation would require an actual interpolating objective. [Google DeepMind's formalization notes](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2205.15033/README.md#L20-L42) flag missing hypotheses in the converse of Theorem 2.6, including strict suboptimality at data points with nonzero subgradient. The necessary direction suffices for an upper bound.

## Related work checked

- [Goujaud, Dieuleveut and Taylor, p. 8](https://arxiv.org/pdf/2310.02015#page=8) discuss the same function class for a heavy-ball update. [Orabona and D'Orazio, NeurIPS 2025, p. 21](https://proceedings.neurips.cc/paper_files/paper/2025/file/e45879046fd900c2536e419e361c94c0-Paper-Conference.pdf#page=21) connect the class with star upper curvature. Their Polyak steps differ from Algorithm 6. [Thomsen et al., 2026, reference 16](https://arxiv.org/pdf/2607.08753#page=12) cite the original paper. I found no A.3 claim there.
- [Condat and Richtárik](https://arxiv.org/abs/2611.32428v1) allow many schedules but apply a smooth gradient and a proximal operator. [Wu, Yin and Dai](https://arxiv.org/abs/2612.01916v1) assume strong convexity. [Vaidyan, Alacaoglu and Friedlander](https://arxiv.org/abs/2611.07334v1) report stochastic rates with logarithmic overhead for an unknown horizon. [Beretta et al.](https://arxiv.org/abs/2611.27922v1) and [Cesari and Colomboni](https://arxiv.org/abs/2612.11644v2) study constant steps on Lipschitz problems. None of these abstracts states the proposed deterministic bound.
- [Google DeepMind's coverage record](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2205.15033/README.md#L118-L120) reports the scalar asymptotic and balancing identities proved. [The Lean source](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2205.15033/Papers/arxiv_2205_15033/SubgradientUpper.lean#L789-L807) defines the conjecture and proves an unfolding equality. It leaves the inequality open. This was a source inspection only.

## Search record, 24 December 2026

- Crossref and OpenAlex title searches, author pages, arXiv and alphaXiv covered the exact title, `Goujaud Conjecture A.3`, `Goujaud 6.A.3 decreasing`, `quadratically upper bounded`, `star upper curvature`, `QG+`, `subgradient` and `last iterate`. The [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W4281649581&per_page=200&select=id,doi,title,publication_date) returned 20 records against a parent count of 24. [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2205.15033/citations?fields=title,authors,year) returned 19 entries including duplicates. Screening used titles and selected full texts.
- GitHub code, issues and commits were searched for `DecreasingStepGDConjecture`, `2205.15033`, `"Goujaud" "Conjecture A.3"`, `gradient_descent_qg_convex_decreasing` and `"quadratic upper growth" "subgradient"`. Code and issues also used `"6.A.3" "Goujaud"`. Direct source checks supplemented sparse search hits. The [Codex and Cinna Davis catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/e0c40bc828cd51b4ca1eb9e83a2c4ac987abafb3/CONTENTS.md) and its partial results yielded no match.
- [Direct X searches](https://x.com/search?q=%22Goujaud%22%20%226.A.3%22&src=typed_query&f=live) used both conjecture numbers with Goujaud, the Lean name, the arXiv number, `"subgradient" "upper growth"` and `"decreasing steps" "QG+"`. Only a JavaScript shell was accessible. Indexed X and legacy Twitter searches using author, identifier and conjecture terms found no announcement. Unindexed or private work may be missing.
- In a follow-up on the same date, Chrome loaded the live X search interface. The Latest tab returned no results for [the author and method](https://x.com/search?q=%22Goujaud%22%20%22subgradient%22&src=typed_query&f=live) or [the preprint identifier](https://x.com/search?q=%222205.15033%22&src=typed_query&f=live). This checks only what the search interface returned for those queries.
