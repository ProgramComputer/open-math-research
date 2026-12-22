# Ordinary descents of permutations with long cycles

Bowen Zuo’s 26 November 2026 preprint proves Alexandersson’s real-rootedness conjecture for the ordinary descent polynomials with minimum cycle length $3\le k\le n$. Theorems 1 and 2 give real-rootedness of the individual rows and of nonzero nonnegative combinations of the full cutoff rows at each fixed size, including the Eulerian and derangement rows. An independent agent-assisted audit matched the theorem to the one-line permutation definition, rebuilt all 499 modules on Zuo’s pinned Lean 4.33.1 release, and checked the transitive axioms of 22 named declarations. [Independent rebuild and theorem comparison](external-verification/README.md) · [Preprint and Lean sources, v1.0.0](https://github.com/AlexZander-666/cycle-minimum-descent-real-roots/releases/tag/v1.0.0) · [Theorem 1](https://github.com/AlexZander-666/cycle-minimum-descent-real-roots/blob/v1.0.0/paper/main.tex#L30-L34) · [Theorem 2](https://github.com/AlexZander-666/cycle-minimum-descent-real-roots/blob/v1.0.0/paper/boundary.tex#L2-L6) · [SymCat attribution](https://www.symmetricfunctions.com/realRootedWords.htm#longCycleDescentsRealRooted)

## Earlier repository results

For permutations of size $n\ge25$ whose cycles all have lengths at least $k$, with $52\log n\le k\le n$, the ordinary descent polynomial has degree $n-2$ and simple nonpositive zeros. The same statement holds for any nonzero nonnegative mixture of the allowed cycle types. These weights can be chosen separately for individual cycle types within this range. Here a descent compares consecutive positions in one-line notation. The logarithm is natural.

For a single cycle the descent polynomial is real-rooted in every size. Its only repeated root occurs at size five, where the polynomial is $6t(t+1)^2$. The argument uses the Gessel–Reutenauer necklace enumeration, a disk bound for its polynomial input, and a differential operator that preserves simple roots after factoring out a cubic. [Complete paper](paper.pdf) · [LaTeX source](paper.tex) · [Original question](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L40-L96)

**⬜ None for the repository arguments.** The long-cycle-length bound is analytic. The proof for single cycles uses exact checks in sizes 1 through 79. A second implementation computes the coefficients from the primitive-word period recursion and counts sign changes using only Python integers. It handles the double root at size five separately. Run from this folder.

~~~sh
python3 -I -O verify_single_cycles.py --check-archive results/cycle_research_single.jsonl
~~~

The proof and the exceptional case were independently reviewed within the project with GPT-6.2 Sol assistance. The literature comparison in the manuscript credits the existing weighted Euler transform results. Zuo’s independent Lean proof covers the single-cycle conclusion for sizes at least three. It permits weights on whole cutoff rows. Theorem 1 here permits separate weights on each admissible cycle type. The repository arguments and this finer mixture result have no Lean or Rocq verification. [Standalone verification source](verify_single_cycles.py) · [All 79 rows and Sturm reports](results/cycle_research_single.jsonl)

## Build the manuscript

From this folder run `tectonic --keep-logs paper.tex`. Section 3 proves Theorem 1 on cycle types. Section 4 proves Theorem 2 on single cycles.

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/long-cycle-descents/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
