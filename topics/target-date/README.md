# No uniform improvement below two for PackFirstOrDelay

🟩 **Full · Lean 4.37.1** for the disproof of a common competitive constant below two, even with strictly increasing releases. The upper bounds in the paper are outside this formal claim.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25749955.svg)](https://doi.org/10.5281/zenodo.25749955)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean statement](lean/TargetClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

An item released on day $t$ must immediately be assigned to one of the next $\delta$ dates. The cost is the sum of the optimal unit-bin counts at those dates. PackFirstOrDelay (PFD) chooses the earliest available used date where the item adds no cost, and otherwise the deadline. All items on a date can be repacked.

[Heinz et al., §2.1, p. 7, after Theorem 3](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=8) ask whether PFD improves the factor two of PackTogetherOrDelay. See also the [Berlin manuscript, §2.1, p. 5](https://api-depositonce.tu-berlin.de/server/api/core/bitstreams/7528ff35-faac-4ca8-866f-70687342de14/content#page=5). The answer depends on which parameter is fixed.

* **Uniform guarantee.** No single constant below two works. For every $n\ge1$, the [distinct-release construction](paper.pdf#page=3) with $\delta=2n+1$ costs $2n$ for PFD against a feasible $n+1$. The [written upper bound](paper.pdf#page=3) gives a uniform ratio of exactly two.
* **Fixed window.** For each $\delta\ge2$, the improvement is strict. If $C_\delta$ denotes the ratio at that window, [Theorem 1](paper.pdf#page=2) gives the following written bounds. The upper bound is proved in [§§3–6](paper.pdf#page=3). The lower bound here uses simultaneous releases.

$$
2-\frac{2}{\delta}\le C_\delta\le 2-\frac{1}{3000\delta}.
$$

At $\delta=1$ there is no choice of date. The exact values for general fixed windows remain undetermined.

## Reproduce the result

1. With Python 3.9 or later and assertions enabled, run `python3 check.py` here. Expect both constructions through 100 groups, exact offline optimization through four and 13,824 short examples.
2. Run `python3 independent.py`. Expect 262,144 inputs for each window from one through four. The independent search also tests both families through 128 groups.
3. Follow the [clean build and independent kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `TargetDate.resolution : TargetDate.Claim`.
4. From the repository root, with Python and Tectonic installed, run `python3 shared/manuscripts/check.py --build --links topics/target-date/paper.tex`. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted independent review. [Issue #992](https://github.com/ProgramComputer/open-math-research/issues/992).
