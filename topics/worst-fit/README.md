# Worst Fit in online maximum resource bin packing

🟩 **Full · Lean 4.37.1** for the strict and additive competitive ratios in the fixed-order model.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25749558.svg)](https://doi.org/10.5281/zenodo.25749558)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean statement](lean/PackingClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

The goal is to use as many unit bins as possible. Items arrive in order. A new bin may open only if the current item fits nowhere, with exact fits allowed. Worst Fit chooses a least loaded bin whenever it can reuse one. The offline packing knows the input but must obey the same order and opening rule.

**[Theorem 1](paper.pdf#page=1).** On every finite input $I$ of real sizes in $(0,1]$,

$$
2\thinspace \mathrm{OPT}(I)\le 3\thinspace \mathrm{WF}(I).
$$

The [upper bound](paper.pdf#page=2) uses a changing scale to charge each comparison opening to Worst Fit. [Seven items](paper.pdf#page=5) suffice to attain three bins against two. Repeating that block rules out every smaller ratio even with any fixed additive constant and all sizes at most $1/2$.

This answers [Boyar et al., Conjecture 9, §4, p. 11 (2004)](https://math.haifa.ac.il/lea/seminar/lazybp.pdf#page=11) and [Conjecture 12, §4, p. 14 of the authors’ manuscript](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=14) for the [2006 journal article](https://doi.org/10.1016/j.tcs.2006.06.001). Their lower bound for deterministic algorithms gives optimality within that class. The formal theorem proves the ratio of Worst Fit. It does not reprove the lower bound against all algorithms.

## Reproduce the result

1. With Python 3.10 or later and assertions enabled, run `python3 check.py` here. Expect 21,288 exhaustive histories and a 40-to-60 bin comparison on 20 blocks.
2. Run `python3 independent.py`. The separate check includes 752,947 transitions on the twelfths grid. The theorem does not depend on either finite search.
3. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `WorstFit.resolution : WorstFit.Claim`.
4. With Python and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/worst-fit/paper.tex` from the repository root. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review. [Tracking issue #986](https://github.com/ProgramComputer/open-math-research/issues/986).
