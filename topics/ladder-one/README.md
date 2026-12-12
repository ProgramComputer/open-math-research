# Strict interlacing for matchings on two-row ladders

For every positive length, the matching polynomial in the variable counting edges has simple negative zeros. Removing the last column places exactly one zero in every gap between consecutive zeros of the longer ladder. This supplies the cap-one case of the [finite-cap classification](../ladder-caps/README.md). [Proof](proof.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/450)

The graph and packing conventions are those of the ordinary two-row ladder. Alexandersson asked explicitly about caps two and three. At cap one the scalar recurrence was already known. The comparison after deleting both terminal vertices requires a separate argument. [Original ladder question](https://github.com/PerAlexandersson/RealRooted/issues/2646) · [Godsil on matching polynomials](https://doi.org/10.1002/jgt.3190050310) · [Matching polynomials under single-vertex deletion](https://arxiv.org/abs/2607.02756)

## Formal verification

**🟩 Full · Lean 4.36.0.** The theorem starts with matchings as subsets of the ordinary ladder’s edges. Both the Lean kernel and Nanoda accepted the exported proof. [Verification record](verification.md) · [Formal specification](lean/OneStatement.lean) · [Theorem](lean/OneSolution.lean)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25113317.svg)](https://doi.org/10.5281/zenodo.25113317)

[Manuscript](paper.tex) · [Independent review](review.md) · [Prior work](LITERATURE.md)

Run the finite enumeration and rational coefficient checks with Python 3.10 or later using the following command from this directory.

~~~sh
python3 verify.py
~~~

[Expected output](checks.txt)
