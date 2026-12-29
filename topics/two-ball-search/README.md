# Optimal hiding in two-ball multi-look search

🟩 **Full · Lean 4.37.1** for existence of an optimal prefix law for two balls and every finite number of boxes with positive inspection costs.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25748188.svg)](https://doi.org/10.5281/zenodo.25748188)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Written proof](proof.md) · [Lean statement](lean/SearchClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Each inspection costs $c_i>0$ and removes one ball if possible. Success leaves the remaining contents unknown. The Searcher must find both balls. The Hider maximizes the expected total cost against a best response.

**[Theorem 1](paper.pdf#page=2).** Sort the boxes by nonincreasing cost. For some $r$, the Hider can play optimally by choosing an unordered pair $(i,j)$, $i\le j$, with probability proportional to $c_ic_j$ on the pairs with $i\le r$. A double occupancy has weight $c_i^2$. Only $n$ candidate laws are needed for $n$ boxes. The paper gives the value and a matching randomized Searcher policy.

This answers the four-box question of [Kleiner, §9, p. 10](https://arxiv.org/pdf/2608.05406v2#page=10) and proves the two-ball case of the [Lidbetter–Lin conjecture](https://doi.org/10.1016/j.ejor.2019.05.002) as stated [after Example 6, §2.3, p. 12](https://arxiv.org/pdf/1710.05332v1#page=12). Kleiner solved three boxes in [Theorem 1](https://arxiv.org/pdf/2608.05406v2#page=4). Three balls in three boxes and arbitrary ball counts remain open here.

Lean checks optimality against adaptive deterministic policies and a matching response bound against every prior. The paper explains why this covers randomized search and gives further results, including the explicit mixed policy and a formula for all maximizing prefixes.

## Reproduce

Use Python 3.10 or later with assertions enabled. Run both scripts from this directory.

1. Run `python3 check.py`. Expect 251 sorted cost vectors to pass, followed by four examples.
2. Run `python3 reconstruct.py`. Expect 6,912 four-box trees and agreement on 76 cost vectors. This independent implementation also checks the extra-ball identity on 1,728 three-ball trees.
3. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `PairSearch.resolution : PairSearch.Claim`.
4. From the repository root with Tectonic and Python, run `python3 shared/manuscripts/check.py --build --links topics/two-ball-search/paper.tex`. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #974](https://github.com/ProgramComputer/open-math-research/issues/974).
