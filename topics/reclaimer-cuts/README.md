# Reclaimer scheduling with compulsory left work

🟩 **Full · Lean 4.37.1** for the disproof with positive prefix cuts and its extension to any compulsory left work.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25745658.svg)](https://doi.org/10.5281/zenodo.25745658)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean statement](lean/YardClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Independent review](blind-review.md)

[Angelelli, Kalinowski, Kapoor and Savelsbergh](https://doi.org/10.1007/s10951-015-0436-y) ask in [Conjecture 1, §5.1.2, p. 15](https://ndownloader.figshare.com/files/54422627#page=16) whether assigning prefixes of two pads to the left reclaimer and suffixes to the right costs at most $4/3$ of the unrestricted optimum. Both machines must return home without passing. Which prefixes are legal matters.

* **Positive indices as printed before Example 2.** The bound fails. On two populated pads, every assignment giving the left machine any work in prefixes needs at least 567 ticks. A feasible unrestricted schedule uses both machines and takes only 419 ticks. See [Proposition 2](paper.pdf#page=2) and the [three-job instance](paper.pdf#page=3).
* **Empty prefixes and idling allowed.** The sharp bound is $4/3$. The [written proof of Theorem 1](paper.pdf#page=2) constructs a schedule in $O(n^2)$ arithmetic operations. See [§7](paper.pdf#page=11) for the algorithm. This positive result has no Lean or Rocq verification.

The accepted manuscript and [arXiv v2](https://arxiv.org/pdf/1402.4178v2#page=15) use the same positive indices. Their Example 2 leaves one pad empty. We distinguish both conventions without assuming which one the authors intended.

## Reproduce

1. With Python 3.10 or later, run `python3 check_examples.py` in this directory. Expect the five nonempty left cuts and bounds $567/20$ and $419/20$. For a separate check of the positive constructions, run `python3 route_test.py`. Expect 1,777,404 schedules over 401,340 combinations.
2. Follow the [clean Lean build and replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Yard.resolution : Yard.Claim`.
3. From the repository root with Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/reclaimer-cuts/paper.tex`. Expect a matching PDF and successful citation checks.

ProgramComputer used OpenAI Codex for research, formalization, writing and independent agent-assisted reviews. The [initial reviewer](first-review.md) identified a timing correction and contributed the three-job example. A [fresh reviewer](blind-review.md) checked the revised proof, exposition and formal scope. [Tracking issue #923](https://github.com/ProgramComputer/open-math-research/issues/923).
