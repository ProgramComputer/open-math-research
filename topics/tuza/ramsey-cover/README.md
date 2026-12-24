# A Ramsey saving in the fractional triangle packing bound

**Partial theorem toward [Tuza’s conjecture](https://link.springer.com/article/10.1007/BF01787705#Abs1), [Example 1 on p. 706 of his restatement](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2).** Let $t$ be the minimum number of edge copies meeting all triangles of a finite loopless multigraph. Let $x$ be the maximum total weight of a fractional triangle packing, with unit capacity on each copy. Let $a(b)$ be the least independence number of a triangle-free simple graph on $b$ vertices. We obtain

$$
4(2x-t)\ \ge\ a(\lceil t/2\rceil).
$$

Thus the saving $2x-t$ is at least of order $\sqrt{x\log x}$ for large $x$. The [examples of Chapuy and coauthors](https://arxiv.org/pdf/1012.0372v2#page=8) show that this order is optimal. Tuza’s original question concerns integral packings and remains open.

**Formal verification — 🟩 Full · Lean 4.37.1 for Theorem 1, the finite estimate below.** The displayed bound from Corollary 4 uses linear programming duality, a limit and classical Ramsey estimates on paper.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25603688.svg)](https://doi.org/10.5281/zenodo.25603688)

[Theorem 1 and its proof](paper.pdf#page=2) · [LaTeX](paper.tex) · [Lean statement](lean/Specification.lean) · [Checked theorem](lean/Comparison.lean) · [Verification](verification.md) · [Review](review.md) · [Sources](sources.md) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

## Finite theorem

For every positive integer $d$, assign nonnegative integers $w(e)$ to the edge copies so that each triangle has total weight at least $d$. There is a triangle-free simple graph on a subset of at least $t/2$ copies in which every independent set $I$ satisfies

$$
4dt+d|I|\le 8\sum_e w(e).
$$

A triangle uses one copy on each of three distinct pairs of three vertices. The statement also holds with any nonnegative integer lower bound in place of $t$. The proof chooses a cut to keep many candidate copies, joins copies that conflict through a light edge, and limits the cost of discarding heavy copies by counting finitely many thresholds.

## Reproduction

For the written argument use Python 3.10 or later and [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) with its default bundle. From the repository root run

```sh
python3 shared/manuscripts/check.py --build --links topics/tuza/ramsey-cover/paper.tex
```

Expect a clean manuscript check. The [Lean instructions](verification.md#clean-build-and-kernel-replay) reproduce the proof and both kernel checks separately.

ProgramComputer used OpenAI Codex for research, formalization, writing and independent agent-assisted review. No claim of priority or peer review is made.
