# Worst demand splits for selfish routing with heterogeneous latencies

**Equal demands maximize equilibrium cost.** Fix the number of users and the total traffic on parallel links. Each user can split its demand across all links and minimizes its own cost. Each link may have its own strictly increasing, convex, continuously differentiable latency. The maximum is attained when every user has the same demand, and every maximizing split produces the same aggregate link loads.

The fixed-total question for two types appears in [Brun and Doncel, section 6.3, printed p. 223](https://link.springer.com/content/pdf/10.1007/s10479-025-06648-y.pdf#page=21), [Annals of Operations Research 356 (2026)](https://doi.org/10.1007/s10479-025-06648-y).

The [two-type case](prior-reduction.md) already follows from Pradeau and Meunier–Pradeau. Their method compares individual transfers, a comparison that can fail with three users and three distinct links. Here we prove the global maximum for arbitrarily many distinct links and users and identify all ties.

**Formal verification** · 🟩 Full · Lean 4.37.1. [Independent specification](lean/MixedQuestion.lean) · [Theorem and equality criterion](lean/MixedResolution.lean) · [Build and verification record](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25489505.svg)](https://doi.org/10.5281/zenodo.25489505)

## Which splits tie?

Compute the loads $y_j$ at equal demands. The average marginal cost on every used link takes a common value $a$,

$$
f_j(y_j)+(y_j/K)f'_j(y_j)=a.
$$

Here $K$ is the number of users. Unused links have entry prices at least $a$. Let $H$ be the sum of $1/f'_j(y_j)$ over used links. For total traffic $T$, each user's demand $d$ must satisfy

$$
\max_{y_j\gt0} f_j(y_j)
\le a+\frac{d-T/K}{H}
\le \min_{y_j=0} f_j(0).
$$

Omit the right inequality when every link is used. These conditions are necessary and sufficient. In a [three-link example](example.md), every split of six units among three users with each demand in $[1/6,23/6]$ attains the same maximum.

An analyst can therefore compute one symmetric equilibrium and test candidate demand splits against two thresholds. The result assumes unrestricted access to parallel links. It does not determine the worst total traffic, general network behavior or measured operating costs.

- [Proof](proof.md) and [manuscript](paper.tex)
- [Source history and related results](literature.md) and [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/586)
- [Independent reconstruction](independent.md) and [blind review](blind.md), both agent-assisted

ProgramComputer with OpenAI Codex assistance. The proof extends the price comparison in [EDGE Public manuscript 393](https://github.com/LUOLINGc325/EDGE-Public/blob/c5ff843e2bada8e2fb495157d7e08e58a0304734/papers/log-convex-routing-efficiency/paper.md) and gives an exact test for all ties.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/heterogeneous-routing/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
