# Strong equilibrium fails in simple unweighted Max-3-Cut

🟩 **Full · Lean 4.37.1** for the connected three-color counterexample in Theorem 1 and the resulting disproof of universal existence.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25748895.svg)](https://doi.org/10.5281/zenodo.25748895)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Written proof](proof.md) · [Lean statement](lean/CutClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Every player chooses one of three colors and earns one unit for each neighbor using a different color. A **strong equilibrium** excludes coordinated changes that strictly benefit every participant.

**[Theorem 1](paper.pdf#page=1).** There is a connected simple unweighted graph on 1,255 vertices with **no strong equilibrium**. Every coloring has a profitable deviation, regardless of its cut size. In the last remaining pattern, 50 players can each gain one even though the cut loses 70 edges.

This answers the unweighted question of [Carosi, Fioravanti, Gualà and Monaco, §7, p. 12](https://arxiv.org/pdf/1810.09278v1#page=12) and both questions in [Gogoi, §4, p. 15](https://arxiv.org/pdf/2610.04948v1#page=15). [Gogoi](https://doi.org/10.48550/arXiv.2610.04948) and [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-27-op-89/) studied instability at optimal colorings. [Shi](https://doi.org/10.5281/zenodo.24887104) gave weighted examples without a strong equilibrium.

The [written extension, Corollary 5](paper.pdf#page=6), constructs a counterexample for each $k\ge3$. The full Lean verification covers $k=3$. No minimality claim is made.

## Reproduce

Use Python 3.10 or later with assertions enabled. Run both scripts from this directory.

1. Run `python3 verify.py`. Expect 1,255 vertices, 483,270 edges and unit gains for the 50 movers.
2. Run `python3 reconstruct.py`. Expect the independent graph check, 80,601 anchor triples, 1,455 local cases and all 12 final profiles to pass.
3. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `CutGame.resolution : CutGame.Claim`.
4. From the repository root with Python and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/strong-max-cut/paper.tex`. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, verification and independent agent-assisted review. [Tracking issue #981](https://github.com/ProgramComputer/open-math-research/issues/981).
