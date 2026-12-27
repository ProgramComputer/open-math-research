# Adding electric vehicles can increase the charging rate per vehicle on a line

**🟩 Full · Lean 4.37.1** for the line-network disproof [`EV.resolution`](lean/EResolution.lean). See the [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25691081.svg)](https://doi.org/10.5281/zenodo.25691081)

On a line with three charging stations and one vehicle class, the number of uncharged vehicles rises at **every** station. At the last station, the unique optimal rate per vehicle rises by about 27.3% relative to its original value.

| Vehicle counts in path order | Station 1 rate | Station 2 rate | Station 3 rate |
|---|---|---|---|
| $(24,1560,484)$ | $9$ | $9/4$ | $144/121$ |
| $(147,1764,507)$ | $144/49$ | $16/9$ | $256/169$ |

This disproves the [line conjecture following Definition 6.1, p. 12](https://arxiv.org/pdf/2004.05637v1#page=12) of Aveklouris, Vlasiou and Zwart. Both states use the same simplified AC model, the same station-specific voltage limits and utility $u(p)=2\sqrt p$. The first and last voltages stay at their lower limits. A higher middle voltage allows both end stations to draw more power. Supporting prices prove optimality against every feasible allocation, even in the relaxation.

[Written proof](paper.pdf) · [LaTeX source](paper.tex) · [Literature and scope](literature.md) · [Independent reconstruction](review/reconstruction.md) · [Blind review](blind-review.md) · [Issue 814](https://github.com/ProgramComputer/open-math-research/issues/814)

The [paper, Corollary 3](paper.pdf#page=3) also gives a family with arbitrarily small relative voltage drops for square-root and logarithmic utility. That extension is on paper only. The common-floor case is separate. Failure of the comparison leaves the convergence question undecided.

## Reproduce the checks

From the repository root, run the rational checks with Python 3.9 or newer. They use the standard library.

```sh
python3 -B topics/ev-line/verify.py
python3 -B topics/ev-line/review/reproduce.py
```

Both should print `PASS`. The first gives the ratio $1936/1521$. The second recovers both allocations from the subtree equations and checks the additive difference $6640/20449$.

To rebuild the paper, install Tectonic 0.17.0 with its default bundle. Run

```sh
python3 -B shared/manuscripts/check.py --build --links topics/ev-line/paper.tex
```

Expect six HTTP 200 responses and a byte-identical PDF. Omit `--links` for an offline check with a cached bundle.
