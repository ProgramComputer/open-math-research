# The exact social cost of truthful two-facility location

🟩 **Full · Lean 4.37.1** for the finite-population social-cost question of [Kanellopoulos and Voudouris, §5, p. 38](https://arxiv.org/pdf/2610.18006v1#page=38).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25740992.svg)](https://doi.org/10.5281/zenodo.25740992)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Two labeled facilities must occupy distinct sites from a finite public list in a metric space. Each agent reports a location and pays the sum of her distances to the facilities she publicly approves. For every $n\ge2$, the best worst-case ratio of expected social cost to optimum among universally strategyproof mechanisms is

$$
3+2\frac{hl-n}{h^2+l^2},\qquad h=\lceil n/2\rceil,\quad l=\lfloor n/2\rfloor.
$$

This gives $4-4/n$ for even populations and $4-(4n+2)/(n^2+1)$ for odd ones. A population split as evenly as possible between the two single approvals forces the ratio. Allowing approval of both facilities does not increase it. Maximum cost, the line and truthfulness in expectation alone are separate questions.

## Reproduce

1. With Python 3 and assertions enabled, run `python3 small.py` in this directory. Expect maxima $99/130$, $9/10$ and $304/309$.
2. Run `python3 reader.py` for the independent tests. Expect three metric checks and 75 mixed profiles. The [review](blind-review.md) explains the two extensions of the star metric.
3. Follow the [clean build](verification.md#clean-build-and-kernel-replay). Expect acceptance of `TwoFacility.resolution : TwoFacility.Claim`.
4. With Tectonic and Python 3, run `python3 shared/manuscripts/check.py --build --links topics/truthful-pair/paper.tex` from the repository root. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, writing, formal verification and independent agent-assisted review. [Tracking issue #892](https://github.com/ProgramComputer/open-math-research/issues/892).
