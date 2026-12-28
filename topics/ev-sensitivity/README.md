# Optimal charging power can fail to be locally Lipschitz

**🟩 Full · Lean 4.37.1** for the disproof in [Theorem 1](paper.pdf#page=1). See [`Sens.resolution`](lean/LResolution.lean), the [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25721152.svg)](https://doi.org/10.5281/zenodo.25721152)

On a fixed four-station tree, two nearby populations can differ by order $t^2$ while the unique optimal aggregate powers differ by order $t$. No finite multiplier bounds the response throughout a neighborhood of the positive population $(9/2,20,324/25,324/25)$.

This disproves the [conjecture following Lemma 3.1 on p. 158](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=9) of Aveklouris, Vlasiou and Zwart. In the simplified AC model, the two leaf stations exchange power. The upstream voltage floors allow two choices of supporting prices that cancel the first-order change in the **difference between the two inputs**. Both allocations have rank-one witnesses and are unique in aggregate power even in the conic relaxation.

The [journal article](https://doi.org/10.1287/stsy.2021.0084) allows resistance-to-reactance ratios $2,1,1$ along a path. The earlier constant-ratio case remains open. The result leaves uniqueness of fluid trajectories undecided. It addresses sensitivity of the mathematical optimizer, with no claim about typical operating conditions.

[Sections 4 and 5](paper.pdf#page=4) prove on paper that the sharp two-point Hölder exponent for this relaxed example is $1/2$. The general upper bound uses square-root utility and a compact convex capacity region containing zero. These extensions are outside the Lean claim.

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Literature](literature.md) · [Independent specification](lean/spec.md) · [Reconstruction](review/reconstruction.md) · [Blind review](blind-review.md) · [Issue 819](https://github.com/ProgramComputer/open-math-research/issues/819)

## Reproduce the checks

With Python 3.9 or newer, use the standard library and keep assertions enabled. From the repository root run

```sh
python3 -B topics/ev-sensitivity/verify.py
python3 -B topics/ev-sensitivity/review/reproduce.py
```

The first command checks five rational pairs and ends with `PASS. Five rational pairs.` The independent checker verifies polynomial bounds throughout $0\lt t\le1/100$ and ends with `All exact checks passed.`

With Tectonic 0.17.0 and its default bundle installed, run

```sh
python3 -B shared/manuscripts/check.py --build --links topics/ev-sensitivity/paper.tex
```

Expect a byte-identical PDF and a passing record check. Omit `--links` for an offline build with a cached bundle.
