# An unshifted determinant for long-cycle excedances

For a permutation on $[n]$ with every cycle of length at least $k$, let $E_{n,k}$ count strict excedances by degree. This research package treats the determinant used to join consecutive root lists for $E_{n,k}$ and $E_{n+1,k}$. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#openProblemsPermutations) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

At an angle $0<\theta<\pi/2$, write $s=\pi\cot\theta$ and let $Y_n$ be the row normalized by its principal residue. Center the successor by setting $Z=(Y_{n+1}-Y_n\cos\theta)/\sin\theta$. The original determinant has the sign of

$$
Y_n\cos(n\theta)-Z\sin(n\theta).
$$

If the errors of $Y_n$ and $Z$ relative to $\cos\phi$ and $-\sin\phi$ have respective absolute bounds $b_0,b_1$, its normalized value is at least $\cos(n\theta-\phi)-\sqrt{b_0^2+b_1^2}$. Here $\phi=(n+1)\theta-\mathrm{Im}(L)$ and $L$ is the logarithm of the numerator at the principal pole. The rational calculation bounds $\pi/s+|\mathrm{Im}(L)|$ by $z$. It requires $1-z^2/2>0$ and $b_0^2+b_1^2<(1-z^2/2)^2$. [Projection inequality](FourierSineProjection.lean) · [Original polynomial normalization](OriginalCenteredProjection.lean) · [Principal phase](UnshiftedPhase.lean)

## Verification

🟨 Partial · Lean 4.33.1. The native build checks the projection, the original normalization, the principal-error criterion, the first-rank and height exclusions, the radius-power bound, the rational phase cap and the exponential boundary cap. The new aspect-ten occupation slab passed a separate native build. The hosted audit of the literal paired Fourier errors and the connection from the rectangle certificates to complete root lists are pending. [Original Fourier endpoint](OriginalFourierSineDeterminant.lean) · [Rectangle geometry](ProjectionBoxGeometry.lean) · [Occupation inputs](occupation-slabs.json)

The exact arithmetic partition covers $1000\le n\le N$ and $xk\le n<(x+1)k$ on the inclusive cutoff intervals below. “Before middle” uses the lower bound on the first middle rank. “Empty phase” uses the upper bound on the principal height. The rightmost column gives a downward-rounded lower bound in millionths on $(1-z^2/2)^2-b_0^2-b_1^2$ over the Fourier rectangles.

| $x$ | $N$ | $k$ | Size–cutoff pairs | Fourier | Occupation | Before middle | Empty phase | Minimum slack |
|---:|---:|:---|---:|---:|---:|---:|---:|---:|
| 10 | 1143 | 91–104 | 915 | 58 | 37 | 52 | 0 | 9581 |
| 11 | 1415 | 84–118 | 3234 | 315 | 35 | 26 | 2 | 5627 |
| 12 | 1728 | 77–133 | 5705 | 388 | 14 | 26 | 3 | 3840 |

Run from the repository root with Python 3. The common-pin checker installs the pinned project dependencies in a fresh directory with Lean 4.33.1 and Lake on the path. It pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
p=topics/long-cycle-excedances/sine-projection
python3 -Bu "$p/check_boxes.py" --output /tmp/long-cycle-projection-boxes
python3 -B "$p/generate_slabs.py" /tmp/long-cycle-projection-slabs
python3 -B "$p/generate_fourier.py" /tmp/long-cycle-projection-sources
python3 -B "$p/generate_dispatch.py" /tmp/long-cycle-projection-sources --trees /tmp/long-cycle-projection-boxes
python3 -B "$p/check.py" --plan
python3 -Bu "$p/check.py" /tmp/long-cycle-projection-build
```

The option `--occupation PATH` on the first command independently regenerates all four input records from the occupation certificate program in [research PR 413](https://github.com/ProgramComputer/open-math-research/pull/413). The scalar arithmetic source and the Lean endpoint use separate implementations.
