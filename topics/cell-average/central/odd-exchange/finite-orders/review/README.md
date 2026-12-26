# Independent review of the finite odd orders

Agent-assisted mathematical, implementation and readability review, 26 December 2026. This was an independent review of a partial result with known attribution. No Lean or Rocq coverage.

**Verdict.** Pass under the floating-point and compiler assumptions in [the compact proof](../compact/compact.md#5-arithmetic-allowances). I compared [Cui, Ding and Wu, Conjecture 3.2, arXiv:2212.05045v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) with the result. The authors ask for equality of the two infima and attainment by a nonzero square. This argument covers the ordinary total-degree space, both total degrees at each odd half degree from 257 to 8189, and every directional weight. It makes no claim here for the other half degrees or the tensor-product space.

## Scope and argument

I used the previously reviewed [continuation theorem](../../../path.md), [exchange identities](../../exchange.md), [full-square projection](../../full-square/sign.md) and [tilted determinant](../../oddshift/projection.md). A failure would force an interior triple at a strictly intermediate weight. This explains why the formulas may divide by a positive weight even though the conclusion includes the endpoints. The normalized maximizing square realizes equality. Reflection handles odd total degree.

1. In [the quarter square](../outer/quarter.md) I checked the complex determinant signs using the Wronskian, including the continuous extension at the first axis. Bounding its imaginary part costs one product of amplitudes. I checked the five sums, the running prefix and suffix boundaries, the rotating-frame perturbation, and the shift in the trigonometric average. The phase gain is used only at the small orders and large weights where the lower coefficient bound applies.
2. In [the exterior calculation](../outer/far.md) I checked the cancellation of the common half in the scalar differences, both normalizations after sorting, and the perpendicular projections. The transfer estimates used here follow from the rotation, contraction and energy bounds for either parity of the terminal degree. They require no large-order assumption from the surrounding earlier applications. I checked the telescoping coefficient ratio, the boundary terms for each stopping index, and the reversal of the strict index order in the second determinant sum. At a zero lower radius the finite substitute for a reciprocal is harmless because every relevant minimum takes the other bound.
3. In [the compact calculation](../compact/compact.md) I checked the small-angle exclusions and the conversion of the perpendicular term into the two limiting entries. For a fixed direction the monotone factors give a prefix in the original order and a suffix with one switch in reverse order. The two independently minimized scores lower-bound the same switched sum. Every index occurs at most once in that sum before interpolation. I checked the restricted score on the upper weight interval and its combination with the unrestricted score.
4. The truncated sine stencil reproduces ordinary polynomials through degree 21 on 22 nodes. The two exterior fine points needed for the fourth difference fit inside the ten-step padding after extending the maxima by eight steps. The nine-slot buffer retains all data for each stencil and both coarse endpoints. The frequency bounds hold after the removable sine factor is canceled. The angle cuts retain the four vertices of every cell intersecting the strict triangle. Continuity covers equality. The adaptive remainder subdivisions cover their clipped rectangles.

## Implementation and reproduction

I inspected the three C++ programs and both headers. I checked the positive interval expansions, exterior subtraction allowances, state errors through degree 8190, norm and score perturbations, and the propagation of sample and stencil errors in the product bounds. The compact arithmetic allowance of 0.001 and the normalization loss of 0.0001 together fit below the acceptance threshold of 0.002. These conclusions require the arithmetic assumptions in the proofs.

On arm64 macOS with Apple Clang 21.0.0 I independently rebuilt and ran both exterior programs over the complete range. I also reran selected compact orders including the reported worst case. From this folder use a temporary build directory, with assertions enabled.

```sh
build=$(mktemp -d)
for source in ../outer/quarter.cpp ../outer/far.cpp ../compact/compact.cpp
do
    clang++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra \
        -fsanitize=undefined -fno-sanitize-recover=all "$source" \
        -o "$build/$(basename "$source" .cpp)"
done
"$build/quarter"
"$build/far"
for m in 129 167 319 320 511 512 708 4095
do
    "$build/compact" "$m" "$m" 1
done
```

No sanitizer errors occurred. The three quarter-square maxima were 0.9659197743, 0.9715176218 and 0.9877138820. The exterior check returned 301,523 intervals with maximum accepted cost 0.3439895245. The compact margin at order 708 was 0.0040166375 on the rectangle starting at angles 4 and 4.

I checked the producer's [completed compact log](../compact/compact.log) against the source grids, including the counts at each milestone. The 3,967 orders used 200,757 rectangles and 138,224,367,104 inner indices, including lane padding. The log agrees with the rerun at the minimum. My independent compact runs covered the eight orders above. The complete compact sweep was the producer's.

With Python 3.10 or later, assertions enabled, and the same compiler, run these checks from this folder. I used Python 3.13.5 and the existing [exact moment routines](../../exact.py).

```sh
python3 -B ../compact/coverage.py ../compact/compact.log
python3 -B ../compact/constants.py
python3 -B ../compact/crosscheck.py
python3 -B probe.py
```

The supplied checks passed, including 96 rational identities for mixed sums and 110 stencil tests. My [additional numerical check](probe.py) constructs the transfer by inverting two independent Legendre solutions at 48-digit precision. It compared 84,742 scalar entries, checked the stated sample budgets, and enumerated 1,857,888 switch pairs counting both vector lanes and two score variants. The switch test uses a fixed illustrative restriction of one half on the direction ratio. These are consistency checks. The uniform statement uses the analytic and arithmetic bounds in the proofs.

## Readability

The three parts explain why absolute estimates suffice outside the compact triangle and why retaining a common direction is useful inside it. The compact proof separates the fixed-direction interpolation from the minimization over switches. I requested two clarifications. The revised small-angle bound now explicitly restricts the Legendre degree to at most the terminal degree and the argument to the cell. The quarter-square proof now identifies the two matrices of determinant one. I verified both corrections. No substantive objections remain.
