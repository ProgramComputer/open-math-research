# Whittle indexability fails for multistate monitoring

🟩 **Full · Lean 4.37.1** for the disproof of the universal C-type conjecture by a quadratic three-state example. The target is [Chen, Liew and Shao, §VII.B, p. 16, final paragraph](https://arxiv.org/pdf/2102.06384v2#page=16), after the binary theorem.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25738319.svg)](https://doi.org/10.5281/zenodo.25738319)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

A higher observation price can justify an earlier update. In this example, observing one slot sooner makes the monitor much less likely to see the state that calls for an immediate follow-up. The average rate of observation falls.

**Counterexample.** Use the transition rows $(2,27,71)/100$, $(88,2,10)/100$ and $(98,1,1)/100$. After seeing state 3 and waiting twice, the belief is the third row of $P^3$. With quadratic uncertainty $1-\sum_i b_i^2$ the forced stationary decision there is to wait at price $43/200$ and observe at $47/200$. No choice among stationary optima gives nested passive sets. The [formal claim](lean/MonitorClaim.lean) uses deterministic stationary policies and expected averages. Section 7 gives the argument checked in Lean.

Theorem 1 and Proposition 5 in the paper also cover Shannon entropy, stationary randomization, recurrence, almost-sure bounds and open sets of examples on at least three states. These extensions have written proofs. The binary theorem stands.

## Reproduce

Use Python 3.10 or later with assertions enabled. From the repository root run the rational checker. It prints four cost comparisons and the activation rates and ends with a pass. With Tectonic and its TeX bundle, the second command checks the clean build, PDF and references.

~~~sh
python3 topics/monitoring-index/verify.py
python3 -B shared/manuscripts/check.py --build --links topics/monitoring-index/paper.tex
~~~

Follow the [Lean build and kernel replay](verification.md#clean-build-and-kernel-replay) for the full formal check. [Issue #861](https://github.com/ProgramComputer/open-math-research/issues/861) records the research history. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.
