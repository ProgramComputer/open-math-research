# Consecutive interlacing for permutations with a minimum cycle length

For $k\ge3$ and $n\ge k$, define $E_{n,k}(t)$ by summing $t^{\mathrm{exc}(\pi)}$ over permutations of $[n]$ all of whose cycles have length at least $k$. Write $P_{n,k}(t)=E_{n,k}(t)/t$. The zeros of $P_{n,k}$ and $P_{n+1,k}$ are simple, strictly negative and strictly interlace, with the larger row supplying both outer zeros. Restoring the simple zero at the origin gives the real-rootedness and consecutive weak interlacing in Alexandersson’s original conjecture. [Alexandersson’s original statement](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/0561796d967ec01ab739a53449a759a18103a3f9/tex-source/realRootedOpenProblems.tex#L37-L51) · [Current theorem entry](https://www.symmetricfunctions.com/realRootedWords.htm#conjLongCycleExcedances)

**Formal verification**　🟩 Full · Lean 4.36.0

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.24817517.svg)](https://doi.org/10.5281/zenodo.24817517)

[Lean theorem](../lean/publication/sources/OriginalLongCycleExcedance.lean) · [Build, axiom audit and independent replay](../lean/publication/verification.md) · [Separate statement](../lean/publication/sources/AuditLongCycleAll.lean)

## Manuscript

[Compiled article](../paper.pdf) · [TeX source](../paper.tex) · [Large-cutoff proof](../all-large-cutoffs.tex) · [Detailed estimates and certificate checks](../range-details.tex) · [Reader report](../manuscript-review.md)

Section 17 covers the argument from cutoff seven. Section 18 proves the full statement. The verification and attribution discussion on page 38 explains how the Lean proof uses Zuo's results through cutoff seven. Use Python 3.10 or later and Tectonic 0.17.0 with its default bundle. From the repository root, run

~~~sh
python3 shared/manuscripts/check.py --build topics/long-cycle-excedances/paper.tex
~~~

Expect a PASS line for the article. [Build environment and checks](../../../shared/manuscripts/README.md)

## Proof and attribution

The [written proof](../paper.pdf) ([TeX](../paper.tex), Section 18) combines ProgramComputer’s argument for cutoff three and every cutoff from seven onward with Bowen Zuo’s theorems for four, five and six. The Lean proof uses Zuo’s [fixed-cutoff modules for three through six](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.2.0) and [seven](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.3.0), then ProgramComputer’s proof for every larger cutoff and the assembly over the original permutation sums.

The [blind review](blind-review.md), [case review](assembly-review.md) and [cutoff-four recheck](final-review/amendment.md) are agent-assisted mathematical reviews. Their descriptions of incomplete formal coverage predate the end-to-end Lean proof. The [statement audit](../lean/publication/statement-review.md) checks the strict inequalities, the common zero and the two adjacent sizes. [Research history and reports of related work](https://github.com/ProgramComputer/open-math-research/issues/4)
