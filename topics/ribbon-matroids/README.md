# Ribbon matroids have the Narayana polynomial

For every connected lattice path matroid with a nonempty ribbon diagram and rank $r$, the $Z$-polynomial is the Narayana polynomial $N_{r+1}$ and has exactly $r$ simple negative roots. Alexandersson’s original conjecture states the coefficient identity and real-rootedness. [Alexandersson’s conjecture, 24 November 2026](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L496-L506) · [Author’s issue, item 4](https://github.com/PerAlexandersson/RealRooted/issues/2650)

[Proof](proof.md) · [Theorem 3 and proof, pp. 2–3](paper.pdf#page=2) · [Manuscript](paper.pdf) · [TeX source](paper.tex) · [Original blind review, before the full Lean proof](review.md) · [Blind formal coverage review](formal-coverage-review.md) · [Independent flat computations](results/ribbons.jsonl)

**🟩 Full · Lean 4.** Lean proves the Narayana coefficient identity and all $r$ simple negative roots from the boundary paths of the original ribbon matroid. The official Lean kernel and Rust Nanoda replayed the same export, including the comparisons with the separate source and publication statements. [Lean theorem](lean/publication/RibbonNarayana.lean) · [Reproduce the check](lean/README.md) · [Verification record](verification.json)

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.24564954](https://zenodo.org/badge/DOI/10.5281/zenodo.24564954.svg)](https://doi.org/10.5281/zenodo.24564954)

The theorem uses the standard nonempty ribbon convention. Lean also checks $Z=1$ under the optional rank-zero convention. The singleton coloop with an empty-area diagram belongs to the written rank-one argument. The extension to arbitrary noncrossing polygon diagonals has a written proof and a conditional Lean reduction. [Formal scope](lean/README.md) · [Proof](proof.md)

## Independent proofs

[SymCat](https://www.symmetricfunctions.com/schubertMatroidZ.htm#ribbonMatroidZNarayana) credits **Steve Raj and ProgramComputer** with independent proofs on 25 November 2026. Both delete noncrossing chords to reduce to a cycle. The catalog cites Raj’s working draft *Outerplanarity from the Z-polynomial of a graphic matroid* and [ProgramComputer’s original proof](https://github.com/ProgramComputer/open-math-research/blob/d27bf1897bff2f426d57bea5efdbc9fca6f17d4f/topics/ribbon-matroids/proof.md). The [joint credit recorded on 26 November](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/a3fef6450ca1a091e543c65d89b49a0d302c0a8d/tex-source/schubertMatroidZ.tex#L192-L205) supersedes the earlier single-author attribution. [Catalog source, 21 December 2026](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/3ea0aadabdf353c0f7eee0c76d238c2190559210/tex-source/schubertMatroidZ.tex#L348-L367)

## Build the manuscript

Run from this topic folder with Tectonic 0.17.0.

~~~sh
tectonic paper.tex
~~~

## Reproduce the finite checks

The flat-lattice computation covers every inner word through ground-set size 12 and four larger examples, for 2,051 ribbons. Run from this topic folder with Python 3.10 or later.

~~~sh
python3 -I -O code/ribbon.py --verify
~~~

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ribbon-matroids/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
