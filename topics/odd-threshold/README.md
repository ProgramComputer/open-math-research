# Finite history suffices for optimal threshold factors at every odd order

**Proof of [David I. Ketcheson’s Conjecture 4.5.1](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70)** (2009 dissertation, §4.5.3, p. 48).

Fix a positive stage bound $s$ and an odd order $p=2n+1$ with $n\ge0$. Among explicit general linear methods for linear autonomous equations, let $R_{s,k,p}$ be the optimal common radius of absolute monotonicity for $k$ steps of history. Some finite $k_0\ge1$ satisfies

$$
R_{s,k,p}=R_{s,k_0,p}\qquad\text{for every }k\ge k_0.
$$

For a designer of time integrators, this rules out an infinite sequence of strict gains from retaining more past states at fixed order and stage count. It gives no explicit cutoff, speedup, or conclusion about nonlinear order conditions.

## Proof

[Manuscript PDF](paper.pdf) · [LaTeX source](paper.tex) · [Sources and prior results](literature.md) · [Research record](https://github.com/ProgramComputer/open-math-research/issues/685)

A missed positive radius has a separating polynomial for each finite history. Passing to a limit can lose the top degree and strict inequalities. The proof restores the degree by division and multiplication, then perturbs the separator to handle every history at once. This excludes a whole interval about any missed positive radius. A positive supremum must therefore be attained at a finite history.

Németh and Ketcheson proved the one-stage case in [Theorem 6.1(i)](https://arxiv.org/pdf/1504.03930v2#page=19). First order is also known for every stage count. The argument here handles the remaining range $s\ge2$ and odd $p\ge3$ as well.

## Formal verification

🟩 Full · Lean 4.37.1 checks the original order equations and derivative signs on the entire interval.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25634183.svg)](https://doi.org/10.5281/zenodo.25634183)

[Polynomial statement](lean/KPolynomial.lean#L40) · [Proof](lean/KTransfer.lean#L125) · [LP statement](lean/KQuestion.lean#L40) · [LP proof](lean/KSolution.lean#L35) · [Build, audits and review responses](verification.md)

[Blind mathematical and formal review](blind-review.md) · [Independent manuscript review](reader-review.md). Both reviews were agent-assisted.

## Rebuild the paper

Use Python 3, Tectonic 0.17.0 and its default bundle. Run this from the repository root.

```sh
python3 -B shared/manuscripts/check.py --build topics/odd-threshold/paper.tex
```

Expect a `PASS` line and a byte-for-byte match to the five-page PDF. Add `--links` to check citation targets with curl.

ProgramComputer directed this work with OpenAI Codex assistance in the research, writing, formalization and review.
