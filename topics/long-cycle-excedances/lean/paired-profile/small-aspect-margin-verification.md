# Exact margins for the two low-aspect determinant estimates

Lean 4.33.1 checks two inequalities for the rational cost function. At aspects two through three the cost plus 19,697 millionths is at most 54/55. At aspects three through four the cost plus 145,673 millionths is at most 54/55. The respective angular ratios are 1/2 and 73/109. A second declaration bounds the single-primitive contribution at each lower endpoint. [Lean statements](SmallAspectMargins.lean) · [Cost formula and independent arithmetic](../../sine-comparison/small-aspect-cost.md)

An independent agent read both declarations, reproduced the inequalities directly from the frozen rational tables and audited the hosted build at commit `907957ca90c46c2cfa6cdab56a139479e4aa1736`. The log identified all 136 compiled repository modules in dependency order. Each compiler input matched the corresponding Git object byte for byte. The target module has SHA-256 `6681b83c0d898df307a2ce8acbe3918b00ead4a4995280e1e724e533b35ee9a7`. Bundled `leanchecker --verbose SmallAspectMargins` exited zero. Both named axiom reports contained exactly `propext`, `Classical.choice` and `Quot.sound`. [Successful focused job](https://github.com/ProgramComputer/open-math-research/actions/runs/46893990872/job/143505336317) · [Audited source](https://github.com/ProgramComputer/open-math-research/tree/907957ca90c46c2cfa6cdab56a139479e4aa1736)

The compiler commit was `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib was `0df444a360eaa60ab8c11dca51a86af692955474`, and the supplying project was `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. Hosted artifact 15613505444 has ZIP SHA-256 `1e923a2c0d55e943a74590bae634ec07c5a8ddfb32a4a6c0ecd15a6da9a73bf7`; the enclosed report has SHA-256 `c8b51dfb54b5267bc79db4a06c06205fdd633182de58917a40387c79da194a04`. The earlier broad run at `f1a6c4b` reached its time limit after 140 of 151 module replays. The completed focused replay establishes the stated inequalities. [Earlier broad run](https://github.com/ProgramComputer/open-math-research/actions/runs/46885540056)

From the repository root, use the pinned Lean tools and a fresh destination directory. The optional retained-imports argument is documented by the driver.

```sh
python3 -Bu topics/long-cycle-excedances/lean/paired-profile/check-small-aspect-margins.py /tmp/small-aspect-margins
python3 -Bu topics/long-cycle-excedances/sine-comparison/check-small-aspect-cost.py
```
