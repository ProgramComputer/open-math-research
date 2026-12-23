# Sharp last-iterate dual objective bound for ADMM

**Theorem.** Apply ordinary two-block ADMM to minimize $f(x)+g(z)$ subject to $Ax+Bz=b$. Assume a feasible saddle point, attained block minima and positive relative strong convexity moduli $c_1,c_2$ for the maps $A,B$. Let $D$ be the infimum of the ordinary Lagrangian over both blocks. For arbitrary starting values, fixed penalty $0\lt t\le c_1$ and $N\ge4$, the final dual error satisfies

$$
D(\lambda^\star)-D(\lambda^N)
\le \frac{\Vert\lambda^0-\lambda^\star\Vert^2+t^2\Vert B(z^0-z^\star)\Vert^2}
{4Nt+2c_1c_2/(c_1+c_2)}.
$$

This proves the first conjectured inequality after Example 3 in [Zamani, Abbaszadehpeivasti and de Klerk, Section 3, p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19), [Mathematical Programming 208 (2024)](https://doi.org/10.1007/s10107-023-02037-0). The authors' Theorem 3 gives the denominator $4Nt$. The [primal residual conjecture](../admm-residual/README.md) concerns the final constraint violation.

**Formal verification** · 🟩 Full · Lean 4.37.1 for the conjectured inequality, including finiteness of the final dual value. [Independent statement](lean/AdmmDualValue.lean) · [Theorem](lean/AdmmDualResolution.lean) · [Verification record](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25571999.svg)](https://doi.org/10.5281/zenodo.25571999)

[Proof and scalar equality case (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](literature.md) · [Issue #624](https://github.com/ProgramComputer/open-math-research/issues/624)

## Why the bound improves

The first block uses the previous second block. This creates an error when we evaluate the dual function at the final multiplier. The proof retains enough of the last squared change to cover that error. Shifting the multiplier by a multiple of the residual then recovers both curvature contributions. See Theorem 1 and Sections 2–5. The scalar example in Section 6 proves sharpness on paper for every allowed choice of parameters.

For a numerator at most one, $t=1$ and $c_1=c_2=8$, the new bound certifies an error of at most $1/24$ after four iterations. The earlier bound requires six. This comparison uses worst-case guarantees. Actual running times depend on the problem and the two block solves.

## Reproduce the checks

For the manuscript, install Git, Python 3.10 or later and Tectonic 0.17.0. From the repository root run

~~~sh
python3 -B shared/manuscripts/check.py --build topics/admm-dual/paper.tex
~~~

Expect `PASS` for the paper and a byte match with the committed PDF. For the formal proof follow the [build and replay instructions](verification.md#build-and-replay).

ProgramComputer developed the argument and formalization with OpenAI Codex assistance. See the agent-assisted [independent reconstruction](independent.md), [blind review](blind.md) and [manuscript review and response](manuscript-review.md).
