# A longer queue can lose the optimal switch

🟩 **Full · Lean 4.37.1** for the two fixed-start counterexamples to stationary destination thresholds.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25746890.svg)](https://doi.org/10.5281/zenodo.25746890)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Written proof](proof.md) · [Lean statement](lean/ForestClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Van Oyen and Teneketzis [§3.2, p. 482](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=10) conjecture a threshold policy and describe increasing incentive to switch to a longer queue. We test the following interpretation. Fix the last queue and the lengths of all queues except A. If the server switches to A, the same decision must hold at every larger length of A.

**Disproof for actual destination choices.** On a single optimal trajectory the server must enter A at length one and B at length three. In both states it just emptied C and two jobs wait at B. These are strict decisions in each of the [two original models](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=4).

| Model | Initial lengths along the tandem | Minimum cost | Next cost |
|---|---|---|---|
| [Discounted fees](paper.pdf#page=4) | $(3,1,1)$ | $83605/2048$ | $83606/2048$ |
| [Undiscounted delays](paper.pdf#page=6) | $(3,1,1,0)$ | $447$ | $448$ |

Lean checks both minima, the lower bounds for every competing list and the contradictions. Attainment of the next costs is checked separately. The [odd-length family](paper.pdf#page=2) and [alternation across starts](paper.pdf#page=5) are written results. Our examples leave open thresholds governing only whether to leave a nonempty queue. They also allow other models in which a threshold merely makes a destination eligible.

## Reproduce

1. From here with Python 3.10 or later and assertions enabled run `python3 fixed.py`. Expect 2,112 feasible lists and the discounted costs above. Run `python3 delay.py` for the 583,440 delay lists and both costs.
2. For the family checks run `python3 odd.py` and `python3 verify.py`. Expect all 33 positive odd starts through 65 and the parity formula through 100.
3. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Forest.resolution : Forest.Claim`.
4. From the repository root with Tectonic and Python, run `python3 shared/manuscripts/check.py --build --links topics/forest-switching/paper.tex`. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, verification and independent agent-assisted review. [Tracking issue #962](https://github.com/ProgramComputer/open-math-research/issues/962).
