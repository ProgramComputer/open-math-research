# Threshold admission under forced priority routing

🟩 **Full · Lean 4.37.1** for the discounted and long-run average criteria in the original uniformized model.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25744675.svg)](https://doi.org/10.5281/zenodo.25744675)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean statement](lean/RoutingClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md) · [Manuscript review](manuscript-review.md)

A high-priority arrival must use an idle A server if one exists. Its fallback is B. A low-priority arrival can be turned away. When B is full, how many A servers should the system reserve for future high arrivals?

[Chong, Henderson and Lewis](https://doi.org/10.1017/S0269964817000195) conjectured a threshold rule in [§5.2, p. 11](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=11). For high rewards $P,q$ on A and B and low reward $r$ with $P\ge r>q\ge 0$, [Theorem 1](paper.pdf#page=1) proves that an optimal rule accepts low arrivals on B whenever possible. Otherwise it accepts exactly when the number of busy A servers is below a cutoff. One cutoff works from every initial state for a given criterion.

The value of reserving an A server can fall as A fills. The proof tracks the **sign** of the comparison with $r$. A reversal would force two paths of opposite signs to meet on the occupancy grid. The paper also treats low arrivals with a free choice of pool and randomized or history-dependent decisions. These extensions are outside the Lean statement. Finite horizons are a separate question.

## Reproduce

1. With Python 3.10 or later, run `python3 verify.py` here for 675 exact models. Run `python3 independent.py` for 1,800 policy calculations and Example 5.1. Run `python3 residuals.py` for the 8,187 state checks. These examples illustrate the argument.
2. Follow the [Linux build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Routing.resolution : Routing.Claim`.
3. From the repository root with Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/threshold-routing/paper.tex`. Expect a clean build with all citations and links resolved.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #940](https://github.com/ProgramComputer/open-math-research/issues/940).
