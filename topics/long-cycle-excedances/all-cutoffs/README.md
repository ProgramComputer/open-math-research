# Consecutive interlacing for permutations with a minimum cycle length

For $k\ge3$ and $n\ge k$, define $E_{n,k}(t)$ by summing $t^{\mathrm{exc}(\pi)}$ over permutations of $[n]$ all of whose cycles have length at least $k$. Write $P_{n,k}(t)=E_{n,k}(t)/t$. The zeros of $P_{n,k}$ and $P_{n+1,k}$ are simple, strictly negative and strictly interlace, with the larger row supplying both outer zeros. Restoring the simple zero at the origin gives the real-rootedness and consecutive weak interlacing in Alexandersson’s original conjecture. [Alexandersson’s original statement](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/0561796d967ec01ab739a53449a759a18103a3f9/tex-source/realRootedOpenProblems.tex#L37-L51) · [Current theorem entry](https://www.symmetricfunctions.com/realRootedWords.htm#conjLongCycleExcedances)

**Formal verification**　🟩 Full · Lean 4.36.0

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.24817517.svg)](https://doi.org/10.5281/zenodo.24817517)

[Lean theorem](../lean/publication/sources/OriginalLongCycleExcedance.lean) · [Build, axiom audit and independent replay](../lean/publication/verification.md) · [Separate statement](../lean/publication/sources/AuditLongCycleAll.lean) · [Earlier research build](lean/README.md)

## Manuscript

[Compiled article](../paper.pdf) · [TeX source](../paper.tex) · [Large-cutoff proof](../all-large-cutoffs.tex) · [Detailed estimates and certificate checks](../range-details.tex) · [Reader report](../manuscript-review.md)

Section 17 covers the argument from cutoff seven. Section 18 proves the full statement. The verification and attribution discussion on page 38 explains how the Lean proof uses Zuo's results through cutoff seven. Use Python 3.10 or later and Tectonic 0.17.0 with its default bundle. From the repository root, run

~~~sh
python3 shared/manuscripts/check.py --build topics/long-cycle-excedances/paper.tex
~~~

Expect a PASS line for the article. [Build environment and checks](../../../shared/manuscripts/README.md)

## Proof by cutoff

Every admissible cycle has at least one excedance. A permutation with exactly one excedance therefore consists of a single cycle. Writing that cycle starting at its largest element forces all entries to occur in descending order before the unique ascent from the least label back to the greatest. Consequently the coefficient of $t$ is one. Inversion preserves cycle lengths and interchanges excedances and deficiencies, giving one permutation with $n-1$ excedances. Thus $E_{n,k}=tP_{n,k}$ with $P_{n,k}$ monic of degree $n-2$ and constant term one.

| Cutoff | All-size argument and attribution |
|---|---|
| $k=3$ | ProgramComputer’s proof combines a finite exact prefix with a uniform exterior and middle-root estimate. Bowen Zuo also gave an independent Lean proof and credits the contemporaneous repository result. [Repository proof](../fixed-threshold.md) · [Zuo’s theorem](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/blob/v1.0.0/LongCycleBounds/FixedThreeAllSizes.lean) |
| $k=4$ | Bowen Zuo’s fixed-four theorem compares original sizes $n,n+1$ for every $n\ge4$. [Supplying v1.0.0 release](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.0.0) · [Independent cutoff-four audit](final-review/amendment.md) |
| $k=5,6$ | Bowen Zuo’s two theorems begin with the pairs $(5,6)$ and $(6,7)$, respectively. They give both strict interlacing of the reduced rows and weak interlacing after adjoining zero. [Cutoff five, v1.1.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.1.0) · [Cutoff six, v1.2.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.2.0) |
| $k=7$ | ProgramComputer’s large-cutoff proof includes this case. Bowen Zuo’s independent Lean proof gives strict interlacing of the reduced rows for every lower size $n\ge7$, beginning with $(7,8)$. [Repository argument](../all-large-cutoffs/README.md) · [Zuo’s release](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/releases/tag/v1.3.0) · [Independent rebuild and statement comparison](../external-verification/cutoff-seven/README.md) |
| $k\ge8$ | ProgramComputer’s computer-assisted proof covers every $n\ge k$ by combining the small-cycle and large-size theorems with exact intermediate signs. [Complete large-cutoff argument, manuscript and checks](../all-large-cutoffs/README.md) |

Each case gives the strict alternation of the full lists of nonzero roots. Appending zero to each increasing list gives weak interlacing of the two original polynomials. The first pair at each cutoff is $(k,k+1)$, and these cases exhaust the required cutoffs. [Independent case and attribution review](assembly-review.md) · [Final cutoff-four check and mathematical verdict](final-review/amendment.md) · [Manuscript, Section 18](../paper.pdf)

A fresh-context blind referee accepted the argument and independently replayed the cutoff-three archive, the 6,328 required finite-prefix pairs, all 114,750 finite exterior pairs and all 541,199 intermediate gaps. The manuscript now specifies the extra 693 prefix pairs at smaller cutoffs and the choice of the last lower phase hit before the first upper hit. The report identifies the component theorems and analytic bounds taken as inputs. [Blind mathematical review](blind-review.md)

The literature search found the same permutation counts and recurrences in Rakotoson and Rakotondrajao’s work on associated Stirling Eulerian numbers. On November 26, 2026, repeat searches of GitHub repositories and issues, mathematical indexes and public web results for X used “long-cycle-excedance”, “minimum cycle length” with “excedances” and “interlacing”, and “associated Stirling Eulerian” with “real zeros”. Related results for the number of cycles of a permutation address a different statistic. The conjecturer’s RealRooted library includes an ordinary-descent development. Its repository tree and the public release searches gave no all-cutoff strict-excedance proof. X and preprint indexing are incomplete. The external small-cutoff results carry the separate authorship indicated above. [Associated Stirling Eulerian numbers](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.html) · [Detailed search and scope](assembly-review.md) · [Conjecturer’s Lean library](https://github.com/PerAlexandersson/RealRooted)
