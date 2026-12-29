# FirstFit reassignments when appointments become fixed

🟩 **Full · Lean 4.37.1** for the upper-bound question of Abels, Anapolska and Büsing, [Acta Informatica 63, article 27, §5 after Corollary 17](https://doi.org/10.1007/s00236-026-00543-0). See also the [preprint, pp. 15–16 after Corollary 23](https://arxiv.org/pdf/2402.18469v5#page=16).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25738497.svg)](https://doi.org/10.5281/zenodo.25738497)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

**Corollary 3.** Let $m$ jobs be accepted among $n$ arrivals. For every integer $L\ge 0$ with $2^L\ge m$, FirstFit changes at most $mL(L+1)$ old assignments in total. This gives the proposed $O(n\log^2 n)$ upper bound for arbitrary finite offers, including intervals. The bound permits all shortest paths. The $O(n\log n)$ upper bound for ordinary FirstFit remains open.

A frozen appointment can destroy a short path. The proof measures how tightly groups of jobs compete for their available slots. Losing options only increases that measure. A long path forces a further increase, and feasibility bounds the total.

The [formal specification](lean/BookingClaim.lean) counts actual moves in valid runs with a nondecreasing clock. Theorem 2 on arbitrary deletions and adversarial replacements is a stronger result proved on paper.

## Reproduce

From the repository root use Python 3.10 or later with assertions enabled. Expect 203,391 local cases, maxima of 0, 1, 2 and 4, and a pass. The second command requires Tectonic with its TeX bundle and checks the build, PDF and links.

~~~sh
python3 topics/firstfit-freezing/verify.py
python3 -B shared/manuscripts/check.py --build --links topics/firstfit-freezing/paper.tex
~~~

Follow the [Lean build and kernel replay](verification.md#clean-build-and-kernel-replay) for the full formal check. [Issue #868](https://github.com/ProgramComputer/open-math-research/issues/868) records the research history. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.
