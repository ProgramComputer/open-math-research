# Equal weights at sufficiently large odd half degree

**Partial theorem.** For all sufficiently large $m$, set $n=2m-1$. A square attains the optimal cell-average bound in [Cui, Ding and Wu's Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) for total degrees $2n,2n+1$ and $\theta=0$. The [perturbation result](../interior.md) gives an open interval of directional weights about zero for each such $m$ separately. There is no effective cutoff or uniform interval width here. The [full question](../../README.md) remains open.

The [finite certificate](finite/README.md) adds total degrees 34 and 35 at equal weights and in a neighborhood of them. It also bounds the two scaled distances of any interior obstruction in the odd, equal-weight deformation.

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the mathematical analysis, computations and independent agent-assisted reviews. The proof includes a continuous interpolation certificate with explicit error bounds and stated assumptions about binary64 arithmetic. No priority claim.

## Why only a corner can matter

At equal weights the two maximizing polynomials constrain the residual integration nodes. A product rule provides a starting point. Following a deformation of the two polynomials, a loss of positivity would force a zero of an explicit determinant at a common zero of the two polynomials. As $m$ grows, the determinant test becomes restrictive away from the endpoints. Any sequence of such obstructions must approach a corner on the scale $m^{-2}$ in both coordinates.

1. The [deformation](../deformation.md) explains why it suffices to exclude this triple. The [axis proof](axis.md) excludes both axes in every order. See the [review](axis-review.md). This step also applies to the separate finite-order tests.
2. [Localization](interior/corner.md) forces both scaled distances to stay bounded and away from zero. Its [review](interior/corner-review.md) checks the two determinant expressions. This proof does not require the finite checks in the axis argument.
3. [The limit](interior/limit/limit.md) replaces the Legendre polynomials near a corner by radial Bessel profiles. A cancellation leaves a system affine in the limiting deformation parameter.
4. [The exclusion](interior/bessel/exclusion.md) proves that this limiting system has no solution. An unbounded sequence of bad degrees would have supplied one by compactness. This proves the asymptotic theorem.

The [independent review of the limit and exclusion](interior/bessel-review/review.md) distinguishes the proof from numerical diagnostics. We incorporated its corrections to the endpoint antiderivative, derivative constant and common projection phase.

## Reproduction

Use Python 3.10 or later with assertions enabled, NumPy, SymPy, a C++17 compiler available as `clang++` and ordinary round-to-nearest binary64 arithmetic. The optional review diagnostics also use the system math functions listed in the [review](interior/bessel-review/review.md). The tested environment used macOS arm64, Python 3.13.5 and NumPy 2.5.5. From this directory run

~~~sh
export VECLIB_MAXIMUM_THREADS=1
python3 -B finite.py
python3 -B medium.py
python3 -B axis-review.py
cd interior
python3 -B identities.py
python3 -B corner-review.py
(cd bessel && python3 -B verify.py)
cd bessel-review
python3 -B constants.py
python3 -B replay.py
python3 -B compare.py
~~~

The first three scripts check the finite bounds in the axis proof. The next two scripts check the determinant identities at selected rational inputs. The proof of the limiting exclusion uses all ten pairs of grids in the sixth script. The smallest reported margin is about $1.74683$. The last three scripts independently check the stated constants and compare different methods for computing the profiles. They are supplementary checks.
