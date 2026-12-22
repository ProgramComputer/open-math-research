# A quadratic communication lower bound for DECO-II/KT

**A constant number of averaging steps per round cannot guarantee sublinear network regret, even when the network is known.** On a fixed two-node network the potential-based Krichevsky–Trofimov learner in the plane needs a total of order at least $T^2$ mixing rounds for a uniform sublinear regret guarantee with a prescribed schedule.

[Ortega and Jafarkhani, §VII, pp. 12–13](https://arxiv.org/pdf/2510.15644v1#page=12) conjectured that bounded gossip would suffice in [*Decentralized Parameter-Free Online Learning*](https://doi.org/10.48550/arXiv.2510.15644). Their [revised manuscript](https://github.com/TomasOrtega/DECO/blob/a49283923d11af5d0ae377f7584ec940b52c649e/tex/main.tex#L802-L855) identifies the constant-schedule question after giving a linear per-round sufficient schedule. Their later [Appendix A, p. 11](https://arxiv.org/pdf/2611.31032v1#page=11) reports a different obstruction, choosing a matrix after the fixed budget. Here we fix the matrix first.

## Result

Take [Algorithm 1(ii)](https://arxiv.org/pdf/2510.15644v1#page=3) with unit endowment, the [radial betting map](https://github.com/TomasOrtega/DECO/blob/a49283923d11af5d0ae377f7584ec940b52c649e/tex/main.tex#L371-L389) and

$$
W_{11}=W_{22}=3/4,\qquad W_{12}=W_{21}=1/4.
$$

Let $q(t)$ count mixing steps after round $t$. For every pair of nonnegative integers $n,B$, set $M=n+2$. One sequence of convex 1-Lipschitz losses, fixed **before** the schedule, forces

$$
R_{2M}^{\mathrm{net}}(0)\ge\frac{2^{M-2B}}{1024M^3(2M+1)}
\quad\text{whenever}\quad q(n+1)\le B .
$$

Every other communication count is unrestricted. Uniform sublinear regret with a prescribed schedule therefore requires $8q(t)\gt t-1$ for all sufficiently large $t$ and at least $T^2/64$ total mixing steps for all sufficiently large $T$. A sharper paper corollary gives $\liminf_{T\to\infty}T^{-2}\sum_{t=1}^T q(t)\ge1/4$.

The two nodes first build a large common prediction. A small perpendicular perturbation then makes their second coordinates differ. A loss at one node charges the other node for this difference. Reversing the common direction cancels almost all the gains from the earlier rounds, leaving the disagreement visible in cumulative regret.

[Proof](proof.md) · [Manuscript source](paper.tex) · [Source comparison and search](literature.md) · [Independent reconstruction](replication.md) · [Exact checks](check.py) · [Tracking issue #550](https://github.com/ProgramComputer/open-math-research/issues/550)

## Formal verification

**🟩 Full · Lean 4.37.0** for the finite lower bound with a common legal loss and feedback sequence, the disproof for bounded schedules and the two explicit necessary bounds with constants $8$ and $64$.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25224390.svg)](https://doi.org/10.5281/zenodo.25224390)

[Formal claim](lean/KtQuestion.lean) · [Final theorem](lean/KtResolution.lean) · [Rebuild and axiom audit](verification.md) · [Blind review](review.md)

The proof uses the actual Gamma-function potential and every ordered pair of nodes in the loss. The manuscript separately proves uniqueness of the local gradients, the sharper asymptotic constants and an extra-round construction making zero a hindsight minimizer.

## Scope

A designer with a fixed communication budget cannot rely on the worst-case KT guarantee simply by tuning the number of exchanges to this network. The result concerns the unchanged radial predictor with adversarial convex losses. It gives no universal communication limit on decentralized learning, no obstruction to the [scalar fixed-network guarantee](../fixed-network-kt/README.md), and no estimate of performance on deployed systems.

ProgramComputer with OpenAI Codex assistance. Independent checks and blind review were agent-assisted.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/kt-communication/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
