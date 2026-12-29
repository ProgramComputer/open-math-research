# Largest-belief scheduling fails for seven negatively correlated channels

🟩 **Full · Lean 4.37.1** for the disproof of [Hira, Ayesta, Righter and Verloop, §5.2, Conjecture 1, p. 11](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FC3652AE3DC3E6971B259FAEA0544A54/S0269964826100382a.pdf/div-class-title-the-value-of-preemption-and-observability-in-time-varying-channels-div.pdf#page=11).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25740541.svg)](https://doi.org/10.5281/zenodo.25740541)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Consider seven independent channels with $p=q=999/1000$ and $\mu=3/4$. After a job starts, the scheduler must stay on its channel until success. The scheduler can do strictly better in expected average throughput than always selecting the channel most likely to be on. It chooses the second channel at one particular ranking. Fifteen observations can force this ranking from any legal starting state.

The [original paper](https://doi.org/10.1017/S0269964826100382) proves optimality for two channels and reports simulations through six. This result leaves three through six open. It makes no claim that the improvement is large enough to be useful in practice.

## Reproduce

1. With Python 3.8 or later and assertions enabled, run `python3 check.py` in this directory. Expect all 128 integer equalities to pass and the swap gain to lie between $1/15000$ and $1/14000$.
2. Run `python3 independent.py` to solve the price equations independently and compare with the [integer certificate](certificate.txt).
3. Follow the [Lean build instructions](verification.md#clean-build-and-kernel-replay). Expect a pass for `Channels.resolution : Channels.Claim`.
4. To rebuild the paper from the repository root, install Tectonic and Python 3 and run `python3 shared/manuscripts/check.py --build --links topics/seven-channels/paper.tex`. Expect a clean build and matching manuscript records.

ProgramComputer used OpenAI Codex for research, exposition, formal verification and independent agent-assisted review. [Tracking issue #889](https://github.com/ProgramComputer/open-math-research/issues/889).
