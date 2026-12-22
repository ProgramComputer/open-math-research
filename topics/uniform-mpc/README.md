# When does a long prediction horizon admit a uniform noise gain?

Köhler, Müller and Allgöwer ask whether the gain in [Theorem 3, p. 21](https://arxiv.org/pdf/2005.12413v3#page=21) can be bounded independently of the prediction horizon. See [Appendix B, Remark 12, p. 22](https://arxiv.org/pdf/2005.12413v3#page=22) in the June 2021 extended version of *Constrained nonlinear output regulation using model predictive control*. The question first appears in [v1, Remark 16](https://arxiv.org/pdf/2005.12413v1#page=22). The authors identify Appendix B as additional to the [journal article](https://doi.org/10.1109/TAC.2021.3081080).

**The answer depends on where the optimizer starts.** The regulator equations and signal stability are required on a compact invariant set $\mathbb W$. The observer in (36) produces ambient estimates, which (38) uses directly. Even a small amount of noise can push an estimate out of the set.

* **On the stated domain**, one pair of constants $C,G$ works for the unchanged controller. This holds even when the prediction horizon changes at every step, provided it stays above a fixed threshold. The proof copies only a fixed number of controls and optimizes the remaining tail afresh.
* **For unrestricted ambient estimates**, the printed assumptions alone give no uniform guarantee. In a scalar system with globally Lipschitz data every minimizing plan forces $G\ge(N-1)^2/4$ at every horizon $N\ge2$. A single noise impulse of size $2/(N-1)$ causes unit tracking error two steps from the start. This concerns uniformity across horizons. It leaves the fixed-horizon statement intact.
* **One modification** restores the bound. Use a nearest admissible signal estimate only when initializing the optimization, leaving the raw observer unchanged. Its error inequalities must hold for the applied controls.

The estimate at issue, with $\hat e_t=x_t-\hat x_t$, is

$$
\sum_{t=0}^K(\sigma(x_t)+\Vert\hat e_t\Vert^2)
\le C(\sigma(x_0)+\Vert\hat e_0\Vert^2)+G\sum_{t=0}^K\Vert\eta_t\Vert^2 .
$$

[Scalar counterexample](boundary.md) · [Uniform bound and projection](proof.md) · [Manuscript](paper.tex) · [Original source and literature](search.md) · [Follow-up search and engineering scope](renewed.md)

## Formal verification

**🟩 Full · Lean 4.37.0** for the metric tracking theorem, the projection variant and the scalar disproof of a uniform guarantee under unrestricted continuation.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25222020.svg)](https://doi.org/10.5281/zenodo.25222020)

[Separate formal statement](lean/GainQuestion.lean) · [Final theorem](lean/GainResolution.lean) · [Build, axiom audit and kernel replay](verification.md) · [Blind review](review.md)

The positive theorem uses distances for the input and output weights and quantifies over all observer trajectories satisfying (37a,b). The counterexample checks (36), all three inequalities (37), the original finite optimization, and infinite closed-loop runs. [Verification scope](verification.md#scope) explains the identification with the paper's notation.

## Why this matters

A designer comparing long prediction horizons can check domain coverage and use one error bound across the admissible choices. The result also identifies a failure mode that a bound for each fixed horizon can miss. The assumptions allow input constraints and exclude plant state constraints. The bound can be conservative. There is no claim of measured energy savings, improved flight performance or a safety certificate for a physical system.

ProgramComputer developed this work with OpenAI Codex assistance. The independent reviews were agent-assisted. [Tracking issue #540](https://github.com/ProgramComputer/open-math-research/issues/540)

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/uniform-mpc/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
