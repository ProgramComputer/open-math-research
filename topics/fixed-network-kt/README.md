# Constant gossip for scalar KT learning

For a fixed averaging matrix, **one fixed number of gossip steps per round suffices** for the scalar potential-based DECO-II algorithm with the Krichevsky–Trofimov (KT) potential. The same budget works at every horizon, for every sequence of convex 1-Lipschitz losses, every legal choice of subgradients, every positive common endowment and every fixed scalar comparator.

**🟩 Full · Lean 4.37.0.** [Specification](lean/ScalarQuestion.lean) · [Theorem](lean/ScalarResolution.lean) · [Build and verification](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25237508.svg)](https://doi.org/10.5281/zenodo.25237508)

[Proof](proof.md) · [Manuscript](paper.tex) · [Independent review](independent.md) · [Blind review](blind.md) · [Sources and scope](literature.md) · [Issue #542](https://github.com/ProgramComputer/open-math-research/issues/542)

## The guarantee

Let $W$ be any nonnegative doubly stochastic $N\times N$ matrix with $\rho(W-J)\lt1$, where $J_{ij}=1/N$. Choose $q\ge1$ so every entry of $W^q$ differs from $1/N$ by at most $1/(1024N)$. With this constant budget the all-pairs regret obeys

$$
R_T(u)\le e+u A_T-e F_T(A_T).
$$

Here $e$ is the initial endowment, $F_T$ is the unit KT potential and $A_T$ sums the network means of the negative local subgradients. The worst-case regret is sublinear in $T$ for each fixed $u,e$. The proof charges the effect of past disagreement to slack in the central KT inequality. It needs no bound on the total absolute disagreement itself.

The guarantee uses $qT$ exchanges over the network. On the [authors' two-node matrix, equation (20)](https://arxiv.org/pdf/2611.31032v1#page=6), [exact arithmetic](check.py) gives $66$ as the first exponent meeting this particular sufficient test. Smaller budgets may work. No latency or energy saving has been measured.

## Which question does this settle?

The [constant-gossip question of Ortega and Jafarkhani, `VII, pp. 12–13](https://arxiv.org/pdf/2510.15644v1#page=13) motivates the [precise scalar question](https://github.com/ProgramComputer/open-math-research/issues/542). Their [later counterexample, Appendix A](https://arxiv.org/pdf/2611.31032v1#page=11) chooses a different matrix for each fixed budget. Here the matrix is fixed first. The [two-dimensional lower bound](../kt-communication/README.md) shows why the scalar assumption matters even for a fixed matrix. This result concerns full-precision scalar potential updates. The wealth-based algorithm, compression and general Hilbert-space guarantees are outside its scope.

ProgramComputer with OpenAI Codex assistance. Both reviews were agent-assisted.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/fixed-network-kt/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
