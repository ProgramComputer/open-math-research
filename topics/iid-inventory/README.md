# Disconnected ordering regions in three periods with iid demand

🟩 **Full · Lean 4.37.1** for the counterexample, including real orders, separated intervals and the capacity-step difference.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25747221.svg)](https://doi.org/10.5281/zenodo.25747221)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Written proof](proof.md) · [Lean statement](lean/OrderClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Gallego and Scheller-Wolf [§6, p. 613](https://www.sciencedirect.com/science/article/pii/S0377221799003148/pdfft?md5=01a280b6cac857b872bb5f29d401bcf2&pid=1-s2.0-S0377221799003148-mainext.pdf#page=11) ask whether one interval of stock levels always suffices for ordering in the [finite-horizon iid model](https://doi.org/10.1016/S0377-2217(99)00314-8). [Rossi, Chen and Tarim, Example 3](https://www.pure.ed.ac.uk/ws/files/376590298/RossiEtal2023EJOROnTheStochasticInventoryProblem.pdf#page=8) give a reversal with different demand laws in different periods.

**[Theorem 1](paper.pdf#page=2).** A single two-point law suffices. Demand in each of three periods is 2 with probability $24/25$ and 9 with probability $1/25$, independently. Capacity is 3, setup costs 5 and each unit ordered costs 1. Holding and shortage rates are 2 and 17. With no discount and no terminal cost, the unique initial choices are

| Starting stock | 1 | 2 | 3 |
|---|---|---|---|
| Order | 3 | 0 | 3 |

The decision whether to order persists throughout each open interval of radius $1/2550$ around these stocks. The [capacity-step difference](paper.pdf#page=5) decreases. These results allow real quantities and orders that depend on all past demand. The paper also proves [stability under changes of law](paper.pdf#page=4) and [minimality of three periods](paper.pdf#page=5). Those additional results are outside Lean.

## Reproduce

1. With Python 3.10 or later and assertions enabled, run `python3 verify.py` in this folder. Expect agreement for all 16,384 integer policies at each starting stock.
2. Run `python3 check_affine.py paper.tex` for the independent check over real quantities. Expect all 60 entries and 15 row minima to agree.
3. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Inventory.resolution : Inventory.Claim`.
4. From the repository root with Tectonic and Python, run `python3 shared/manuscripts/check.py --build --links topics/iid-inventory/paper.tex`. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #968](https://github.com/ProgramComputer/open-math-research/issues/968).
