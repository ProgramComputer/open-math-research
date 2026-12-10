# How far can pruning take Semaev box shifts?

**Theorem.** Let $m\ge2$, let $D=2^{m-1}$, and lift the short Weierstrass coefficients and target abscissa to integers. For a modulus $p>1$ and integer root scale $H>1$, a square selection of shifts of $S_{m+1}$ passes the strict determinant comparison exactly when

$$
H^{Dm(m+1)}<p^2.
$$

Every shift must budget its entire translated degree box, including internal zeros. The selection may have repeated upper corners and its column set may have holes. At the scale $H^m\ge p$, no such selection passes, including for secp256k1. This is a limit of one determinant test. Other strategies, the existence of short vectors, and the complexity of prime-field ECDLP remain open here.

**🟩 Full · Lean 4.36.0** for the determinant threshold and secp256k1 corollary.

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.25063349](https://zenodo.org/badge/DOI/10.5281/zenodo.25063349.svg)](https://doi.org/10.5281/zenodo.25063349)

[Proof](proof.md) · [Manuscript](paper.tex) · [Blind review](review.md) · [Independent checker](check.py) · [Standalone claim](lean/BoxStatement.lean) · [Lean proof](lean/BoxSolution.lean) · [Verification](verification.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/480)

## The question and prior work

[Kaarelson v2, §11 problem 2, pp. 56–57](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56) asks about practical decomposition. His [lattice discussion on p. 58](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=58) reports a fit for orders two through six. [Kung, Rev. 7, §4.4, Theorem 4.4 and Table 5, pp. 13–14](https://rist.edu.rs/papers/ecdlp.pdf#page=13) reports the full-box asymptotic exponent and finite pruning tests. The threshold value itself is prior work.

ProgramComputer with AI assistance asked whether *any* finite pruning can beat that limiting exponent, across all dimensions and without a prescribed ambient rectangle. The argument applies to every integral polynomial with the same degree bounds and unit upper corner. It includes an exact criterion for the integer determinant in addition to the exponent bound.

[SEC 2 v2, §2.4.1, p. 9](https://www.secg.org/sec2-v2.pdf#page=13) gives the secp256k1 parameters. The proof uses the equation and modulus only. It makes no claim about key recovery or Bitcoin security generally.


## What remains open

If one charges only for monomials whose coefficients survive in each shifted polynomial, a translated degree box can contain unbudgeted points. The counting proof needs those points. Whether exploiting such cancellations can improve the determinant threshold for the secp256k1 equation remains a separate question.
