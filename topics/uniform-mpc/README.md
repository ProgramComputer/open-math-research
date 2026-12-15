# Can one noise bound cover every long prediction horizon?

Köhler, Müller and Allgöwer ask whether the noisy error-feedback controller in [Theorem 3](https://arxiv.org/pdf/2005.12413v3#page=21) admits a gain independent of the prediction horizon. See [v3, Appendix B, Remark 12, printed p. 22](https://arxiv.org/pdf/2005.12413v3#page=22) and the earlier [v1, Remark 16](https://arxiv.org/pdf/2005.12413v1#page=22). Appendix B is additional material accompanying the [journal article](https://doi.org/10.1109/TAC.2021.3081080).

**Conditional result.** Under the paper's hypotheses, on trajectories where each estimated initial state belongs to the prediction domain $X=\mathbb R^{n_p}\times\mathbb W$, one pair of constants $C,G$ works for all sufficiently large horizons, even if they change at every step. For every finite $K$,

$$
\sum_{t=0}^K(\sigma(x_t)+\Vert x_t-\hat x_t\Vert ^2)
\le C(\sigma(x_0)+\Vert x_0-\hat x_0\Vert ^2)+G\sum_{t=0}^K\Vert \eta_t\Vert ^2.
$$

Copy a fixed number of controls, then choose the rest anew. The cost of the copied controls stops growing with the horizon. Exponential decay of a storage along the original prediction makes the new tail affordable.

**Why the domain matters.** The observer can leave $\mathbb W$. The regulator equations and (35) are imposed there. A scalar-output example with globally Lipschitz continuations outside the set forces $G\ge (N-1)^2/4$ for each horizon $N\ge2$. This conclusion concerns arbitrary continuations. It does not apply to solves in $X$. Projecting only the exosystem estimate passed to the optimizer gives another sufficient condition, with a change to the controller.

## Formal verification

**🟨 Partial · Lean 4.37.0** for the application to Remark 12. Lean checks the entire abstract implication from Bellman, storage, perturbation and observer inequalities. Deriving those hypotheses from the paper and the out-of-domain examples remain on paper. The original question is tracked openly with this distinction.

[Proof](proof.md) · [Source comparison and examples](source-review.md) · [Blind review](review.md) · [Literature](search.md) · [Formal statement](lean/GainStatement.lean) · [Theorem](lean/GainSolution.lean) · [Build and audit](verification.md) · [Issue #540](https://github.com/ProgramComputer/open-math-research/issues/540)

ProgramComputer with OpenAI Codex assistance. This is a model guarantee. No operational performance or flight-safety claim is made.
