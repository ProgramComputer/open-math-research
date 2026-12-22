# Splitting a prism-slice bound can destroy interlacing

For every integer $a\ge6$, the slice of level $a$ with bounds $(1^{2a-2},2)$ and the slice obtained by splitting the final bound into $(1,1)$ have Ehrhart numerators that fail to interlace. This disproves the splitting clause of Ferroni–McGinnis Conjecture 5.12. Individual real-rootedness for general prism slices remains open. [Published Conjecture 5.12, §5.3, p. 1034 (PDF page 22)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BD4DAAE19B3FBECB840B658A189198ED/S0008414X24000233a.pdf/lattice-points-in-slices-of-prisms.pdf#page=22)

At $a=6$, the degree-nine numerator has a root below $-850$ and the degree-ten numerator is strictly positive there. Both have simple negative roots. For $a\ge7$, their next leading coefficients contradict the ordering of root sums that interlacing requires. [Full disproof, Theorem 1 and proof on pp. 1–3](paper.pdf) · [Manuscript source](paper.tex) · [Exact coefficient vectors](certificates/transport_split.json)

**🟩 Full · Lean 4 for the disproof.** The explicit split at $a=6$ is fully formalized. Lean starts with the integer points of the actual geometric dilations, proves affine dimensions 10 and 11, identifies the entire normalized count series, establishes numerator degrees 9 and 10, and proves that the roots cannot alternate. The final theorem has no Ehrhart or dimension hypotheses. [Final theorem](lean/PrismDimensions.lean) · [Formal statement and build](lean/Dimensions.md) · [Kernel verification](verification.json)

[Stable Lean recheck](verification.json) · [64 axiom reports](lean/publication/axioms-4.36.json) · [Reproduce the audit](../../shared/lean/publication/README.md)

**🟩 Full · Lean 4 for the infinite family.** For $a\ge7$ use $b=a-1$ in the family theorem. Lean identifies the geometric counts and affine dimensions, constructs the full numerators, checks the top coefficients and degrees, and excludes weak interlacing of the real-root multisets. The proof bounds the split numerator's real roots above by one and uses the strict gap between the two next coefficients. Together with the separate $a=6$ theorem, this verifies every case $a\ge6$. [Family theorem](lean/PrismFamilyInterlacing.lean) · [Direct reciprocity and reproduction](lean/FamilyFeasibility.md)

**🟩 Full · Rocq for the infinite family.** For every $a\ge6$, Rocq identifies the lattice points of both geometric dilations, proves the affine dimensions, derives the two Ehrhart numerators, and rules out weak interlacing in either orientation. The endpoint proof isolates two roots in one interval. For $a\ge7$, finite differences and interior counts give the top coefficients, and their gap contradicts the required ordering of root sums. [Rocq proof and reproduction](rocq/README.md) · [Final theorem](rocq/PrismFamily.v) · [Verification record](rocq/verification.json)

Archived Lean and Rocq proof sources · [![Zenodo DOI 10.5281/zenodo.24552196](https://zenodo.org/badge/DOI/10.5281/zenodo.24552196.svg)](https://doi.org/10.5281/zenodo.24552196)

## Build the manuscript

Run from this topic folder with Tectonic 0.17.0.

~~~sh
tectonic paper.tex
~~~

## Reproduce the finite checks

The [standalone verifier](verify_counterexample.py) checks the rational sign changes for all 19 endpoint roots. The formal coverage above concerns noninterlacing. The separate claim of simplicity at the endpoint follows from the written proof and the exact signs. [Source comparison](review/stable-lean-source-statement.md) · [Mathematical review](review.md)

Run from this folder with Python 3.

~~~sh
python3 -I -O verify_counterexample.py
~~~

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/prism-splitting/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
