# A single eventual size for all ordered-block thresholds

**External proof reported, independent check pending.** [Chengyi Fang, v1.0.0, Chapter 2, Theorem 1, p. 5](https://doi.org/10.5281/zenodo.25117011) reports all thresholds and sizes. At shape one the weight of a partition with $b$ blocks is $b!$, counting all block orders. Shift one gives the consecutive pair. [Issue #1](https://github.com/ProgramComputer/open-math-research/issues/1) tracks the review. The following statements describe the repository’s own results.

**Reviewed partial theorem.** Let $O_{n,j}(t)$ weight every ordered partition of $[n]$ by $t$ for each block of size at least $j$. There is one old-size cutoff $N$ such that for every $n\ge N$ and $j\ge2$, both consecutive rows have simple negative zeros and strictly alternate. In increasing modulus the next row supplies the first root. When the degree stays fixed the old row supplies the last root, and at a carry the next row supplies it. The cutoff is existential. Formal verification is ⬜ None. [Original conjecture](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L421-L429) · [Research issue #1](https://github.com/ProgramComputer/open-math-research/issues/1)

The [uniform assembly](assembly.md) exhausts all possible sequences of failing ranks. The new [sparse two-term proof](sparse.md) preserves the signed coefficient difference even when the matching zeros are closer than the individual root errors. The new [bounded-radius dense proof](dense.md) matches the two contours by their actual physical residues, which fixes the integer ranks through the overlap. The earlier [theta and moving-pole proofs](../growing-outer-ranks/README.md) supply the other growing-rank cases. [Sparse-arm review](review-sparse.md) · [Dense-arm and assembly review](review-dense.md)

The [explicit growing-degree theorem](../effective-degree/README.md) gives a numerical threshold in terms of the old degree.

[Source and scope comparison](literature.md)

[Fresh-context independent review of the complete assembly](review-assembly.md)

[Verification record and replay commands](verification.md)

[Manuscript source](paper.tex) · [Compiled manuscript](paper.pdf)

From this directory, build with Tectonic 0.17.0.

~~~sh
SOURCE_DATE_EPOCH=1795651200 tectonic paper.tex
~~~

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ordered-large-blocks/uniform-eventual/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
