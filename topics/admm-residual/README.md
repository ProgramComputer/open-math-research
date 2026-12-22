# Sharp last-iterate primal residual for ADMM

**Theorem.** Consider the ordinary two-block alternating direction method of multipliers for minimizing $f(x)+g(z)$ subject to $Ax+Bz=b$. Suppose the objectives have positive strong convexity moduli $c_1,c_2$ relative to $A,B$, respectively. Assume a feasible saddle point and attained block minima. For any starting multiplier and second block, fixed penalty $0\lt t\le c_1$ and $N\ge4$, the final constraint violation satisfies

$$
\lVert Ax^N+Bz^N-b\rVert\le\frac{\sqrt{\lVert\lambda^0-\lambda^\star\rVert^2+t^2\lVert B(z^0-z^\star)\rVert^2}}{Nt+c_1c_2/(c_1+c_2)}.
$$

This resolves the **second** [unnumbered conjecture after Example 3, printed p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19) in [Zamani, Abbaszadehpeivasti and de Klerk, Mathematical Programming 208 (2024)](https://doi.org/10.1007/s10107-023-02037-0). The adjacent dual objective conjecture is separate. The published horizon starts at four. The [source comparison](literature.md) explains the earlier preprint.

**Formal verification** · 🟩 Full · Lean 4.37.1 for the conjectured upper bound. [Independent specification](lean/AdmmQuestion.lean) · [Theorem](lean/AdmmResolution.lean) · [Build and verification record](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25532815.svg)](https://doi.org/10.5281/zenodo.25532815)

[Proof](proof.md) · [Manuscript](paper.tex) · [Independent reconstruction](independent.md) · [Blind review](blind.md) · [Research issue](https://github.com/ProgramComputer/open-math-research/issues/591)

## What improves

Theorem 4 in the paper gives denominator $Nt$. We keep a weighted sum of changes in the first block and use the two curvatures twice, on the sum of all iterates and on the last iterate. A [scalar example](proof.md#equality) attains the improved bound for every allowed choice of the parameters. This additional equality example is proved on paper.

For a known upper bound of one on the numerator, $t=1$ and $c_1=c_2=8$, the new estimate guarantees constraint violation at most $0.1$ after six iterations. The earlier estimate requires ten to certify the same tolerance. Both estimates are worst-case guarantees. Run time, the cost of the two solves and observed performance on applications have not been measured.

ProgramComputer developed this proof with OpenAI Codex assistance. Both mathematical reviews were agent-assisted.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/admm-residual/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
