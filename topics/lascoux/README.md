# Staircase Lascoux numerators and left weak order

For $\rho=(n-1,n-2,\ldots,0)$, let $H_w$ be the numerator of the generating series for the values $(\pi_w x^{k\rho})(1,\ldots,1)$, with the denominator a power of $1-t$. [Per Alexandersson](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture) asks whether $H_w$ interlaces $H_{s_j w}$ at every length-increasing left simple step. [Source correction](https://github.com/PerAlexandersson/RealRooted/issues/1396#issuecomment-7307647170) · [Issue #440](https://github.com/ProgramComputer/open-math-research/issues/440)

## Commuting swaps below the longest permutation

**Reviewed partial theorem.** Start at the reversal $w_0$. Apply any nonempty set $J$ of pairwise disjoint adjacent swaps of positions. Restore one of them, say $i$. For the resulting pair

$$
w=w_0\prod_{j\in J}s_j,\qquad v=s_{n-i}w,
$$

$H_w$ and $H_v$ have simple negative zeros for $n\ge3$, with exactly one zero of $H_w$ between each successive pair of zeros of $H_v$ and no others. At $n=2$ both are constant. The number of swaps is unbounded. The conclusion leaves arbitrary left covers open.

**🟨 Partial · Lean 4.37.0** for this application. Lean verifies the complete [coefficient order theorem](linear-transfer/README.md) used to sign the minors. The specialization of key polynomials, the Eulerian basis argument and the conclusion about zeros are written proofs.

[Proof of the application](linear-transfer/application.md) · [Independent blind review](linear-transfer/blind-review.md) · [Exact computations](linear-transfer/check_application.py) · [Verification record](linear-transfer/verification.md) · [Manuscript](linear-transfer/paper.tex)

[Theorem 2 and proof, pp. 4–8](linear-transfer/paper.pdf#page=4) · [LaTeX source](linear-transfer/paper.tex) · [Scope of the formalization, Section 4](linear-transfer/paper.pdf#page=8) · [Manuscript review](linear-transfer/manuscript-review.md)
