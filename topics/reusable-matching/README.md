# Weighted online matching without duration samples

**One random priority order beats half the benchmark in expectation, even when the scheduler has no information about the duration distributions.** The same guarantee holds against the occupancy linear program, which optimizes over fractional assignments subject to compatibility and capacity constraints.

This answers the last question in [Bei, Tang and Wu, *Beating One Half for Online Bipartite Matching with Reusable Resources*, §6, p. 23](https://arxiv.org/pdf/2610.01993v1#page=23), [1 October 2026, v1](https://doi.org/10.48550/arXiv.2610.01993). Their [weighted reduction](https://arxiv.org/pdf/2610.01993v1#page=17) uses samples for simulated assignments. Their residual scan comparison motivates the proof here.

## Theorem

In the [original model, §2, pp. 5–6](https://arxiv.org/pdf/2610.01993v1#page=5), each resource starts free, pays its fixed nonnegative weight per assignment and becomes available again after an independent positive integer duration. Each resource has its own fixed law. The request sequence is fixed in advance. On seeing a request, the scheduler must decide immediately. It learns a duration only after committing.

For $J=1{,}999{,}999$ and $K=100+2^J$, the policy satisfies

$$
\mathbb E[\mathrm{ALG}]
\ge \left(\frac12+\frac{1}{100K^2}\right)\mathrm{LP}
\ge \left(\frac12+\frac{1}{100K^2}\right)\mathbb E[\mathrm{OPT}].
$$

Here $\mathrm{OPT}$ knows all requests and laws in advance but cannot inspect future draws. The [proof](proof.md) specifies the relaxation and the exact distribution. The policy draws an independent discount for each resource once and always chooses the highest-scoring free neighbor. It keeps this order after resources return.

**Scope.** The gain is positive and extraordinarily small. This establishes that external samples are dispensable for a uniform improvement over half. The proof gives no improvement on the authors' numerical bound with an oracle and no measured benefit on real workloads. The optimal ratio remains open.

[Proof](proof.md) · [Manuscript source](paper.tex) · [Reference policy](policy.py) · [Prior work and search limits](literature.md) · [Issue #541](https://github.com/ProgramComputer/open-math-research/issues/541)

## Formal verification

**🟩 Full · Lean 4.37.0** for the sample-free guarantee, including admissibility, independence from future requests and duration laws, the nonanticipating benchmark and the occupancy bound.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25225670.svg)](https://doi.org/10.5281/zenodo.25225670)

[Formal statement](lean/RmQuestion.lean) · [Theorem](lean/RmResolution.lean) · [Build and audit](verification.md) · [Independent review](independent.md) · [Blind review](review.md)

The formal model assigns a fresh duration cell to each resource and time. Only chosen cells are revealed. The [independent review](independent.md) explains the equivalence with numbering draws by use. The mathematical guarantee concerns ideal randomness and exact comparisons. The Python example is separate from the formal proof.

ProgramComputer with OpenAI Codex assistance. Mathematical reconstruction and blind review were agent-assisted.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/reusable-matching/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
