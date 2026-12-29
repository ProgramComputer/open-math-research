# Threshold and house monotonicity in proportional apportionment

🟩 **Full · Lean 4.37.1** for the six-party impossibility under ex-post quota and exact ex-ante proportionality.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25737747.svg)](https://doi.org/10.5281/zenodo.25737747)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Can one round proportional shares into whole seats so that a larger house never hurts a party and a strengthened coalition never has a smaller chance of reaching any seat threshold? [Aziz, Mackenzie and Suzuki, §6, last paragraph, p. 18](https://arxiv.org/pdf/2609.27956v1#page=18) ask about combining these guarantees. We retain the two proportionality requirements in §3.1 and use their [Definition 3.4](https://arxiv.org/pdf/2609.27956v1#page=7). The two monotonicities alone hold for the rule that assigns every seat to a fixed party.

**Theorem 1.** With six parties and positive integer votes, no family of lotteries satisfies all four requirements. Even allowing a separate coupling for each pair of consecutive houses leads to a contradiction. At 567 seats, the probability that the third party rounds up must equal $567/1134$. Four transfers of one vote and comparisons with smaller houses bound it by $538/1134$. The written proof also allows additional parties with zero votes. We leave the smallest possible number of parties open.

## Reproduce

With Python 3.9 or later, run the integer check from the repository root. It should end with the contradictory inequality. Tectonic with its TeX bundle is needed for the second command, which should report a clean build and a matching PDF.

~~~sh
python3 topics/apportionment/check.py
python3 -B shared/manuscripts/check.py --build --links topics/apportionment/paper.tex
~~~

Follow the [Lean build and independent replay instructions](verification.md#clean-build-and-kernel-replay) for the formal proof. [Issue #850](https://github.com/ProgramComputer/open-math-research/issues/850) records the search for related work. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.
