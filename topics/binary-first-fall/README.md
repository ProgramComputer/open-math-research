# First fall degree of binary summation polynomials

**Theorem.** Take $3\le m\le k\le n$ with $n-1\le m(k-m+1)(m-1)$. In $\mathbb F_{2^n}$ use the first $k$ powers starting at $1$ of any element of degree $n$ as the input basis. For every ordinary binary curve in the model of the paper, any nonzero final argument and any output basis, the first fall degree of the descended $S_{m+1}$ equations is

$$
m(m-1)+1.
$$

In particular the upper bound is attained for every $m\ge3$, even at $k=\lceil n/m\rceil$ for $n\ge2m^2$.

**🟩 Full · Lean 4.36.0** for attainment of the first fall bound.

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.25064285](https://zenodo.org/badge/DOI/10.5281/zenodo.25064285.svg)](https://doi.org/10.5281/zenodo.25064285)

[Proof](proof.md) · [Manuscript](paper.tex) · [Blind review](review.md) · [Independent computation](check.py) · [Formal statement](lean/KWGraded.lean) · [Lean theorem](lean/KWProof.lean) · [Verification](verification.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/479)

## Which question does this answer?

Stavros Kousidis and Andreas Wiemers, [On the first fall degree of summation polynomials](https://doi.org/10.1515/jmc-2017-0022), Journal of Mathematical Cryptology 13 (2019), 229–237, give the [upper bound in Theorem 3.2](https://arxiv.org/pdf/1906.05594#page=8), printed page 234. They expect [sharpness in §4 immediately before (4.1)](https://arxiv.org/pdf/1906.05594#page=11), printed page 235. Their leading form and linear relation supply the starting point. Separating all its conjugates gives the matching lower bound.

Sharpness means that the uniform bound cannot be reduced. The proof does not claim equality for every input subspace. Equation (4.1) asks about regularity, which this result leaves open. The fields here have characteristic two. There is no conclusion about prime-field secp256k1 or the cost of recovering a discrete logarithm.
