# Reified rational amplitude checks

The reified checks use the same 104 intervals and 57 cutoff groups as the
[executable ledger](rational-certificate.md). Each generated height stores one
vector of rounded coefficients. Each cutoff group stores one vector of rounded
powers. Lean checks the integer dot-product cap and the exact rational
prefactor and margin inequalities for each resulting box. It separately checks
the upward power recurrence for each of the 57 cutoff vectors.

The coefficient trace stores the radius, exponential seeds and lattice and
Poisson states at short block boundaries. Lean validates the initial constants
and each block against the exact recurrence. At the first degree after the
last needed Poisson contribution, a checked equality drops the Poisson list.
The lattice recurrence continues through degree 498. The linkage modules
compare the concatenated block coefficients and the first coefficient against
the common scalar vector, and check that each scalar box uses the traced radius
and height endpoints.

Each generated numerical comparison uses `decide +kernel`. Python
generates the inputs. The proofs compare them against the Lean definitions.
The [scalar reader](RationalAmplitudeScalarRead.lean) interprets validated weights
and dot products in real units. The [coefficient reader](RationalAmplitudeHeightRead.lean)
starts from a validated seed and preserves the upward lattice and Poisson
bounds through the complete trace. It takes real bounds for the original
log-numerator coefficients as input. The analytic and original-row bounds
are separate from these arithmetic checks.

## Reproduction

Use the compiler and mathlib pins in [the ledger notes](rational-certificate.md).
From the repository root:

```sh
topic=topics/long-cycle-excedances/aspect-20/middle/two-circles
build=$(mktemp -d)
export LEAN_PATH="$build:$LEAN_PATH"
python3 -B "$topic/generate_reified_amplitude.py" "$build"
python3 -B "$topic/generate_height_blocks.py" "$build" --links
for module in RationalAmplitudeArithmetic RationalAmplitudeReaders RationalAmplitudeScalar RationalAmplitudeScalarRead RationalAmplitudeHeightStep RationalAmplitudeHeightRead; do
  lean -DwarningAsError=true --root="$topic" -o "$build/$module.olean" "$topic/$module.lean" || exit
done
lean -DwarningAsError=true --root="$build" -o "$build/RationalAmplitudeWeights.olean" "$build/RationalAmplitudeWeights.lean" || exit
for source in "$build"/RationalAmplitudeHeight[0-9][0-9][0-9].lean "$build"/RationalAmplitudeHeight*Trace.lean "$build"/RationalAmplitudeHeight*Link.lean; do
  lean -DwarningAsError=true --root="$build" -o "${source%.lean}.olean" "$source" || exit
done
```

The generators accept `--start` and `--stop` for a half-open interval of
zero-based height indices. Each height uses blocks of at most eight degree
updates. Scalar, trace and linkage modules within the same stage can be
checked independently.

## Native verification

The source commit `2c38cccb335af22c5e986a8359e38e2cfab5fc4c` passed a
warning-as-error native build with the pins above. The build checked the
cutoff-weight module and 104 scalar, 104 coefficient-trace, and 104 linkage
modules. The scalar declarations cover all $104\cdot57=5928$ boxes. The
coefficient declarations check each height's seed and consecutive degree
blocks through 498. The linkage declarations verify that the scalar
modules use those same coefficients, radii, and height endpoints.

The SHA-256 of the 313-source `shasum -a 256 ./*.lean` manifest, run inside
the generated directory before writing any additional Lean sources, is
`1ccc1d30416615b99ab18ca9e4836b8763f7b722b144b19e395413546eb34a20`.

The compiled scalar and coefficient readers report only `propext`,
`Classical.choice`, and `Quot.sound`. The first, tightest, and last height
modules were separately queried. Their scalar and seed theorems report
the same three axioms. Their `certifiedTrace`, `costs_match`, and
`box_layout` declarations are axiom-free. This receipt is for Lean's
native kernel.

## Continuous interpretation

The [height reader](RationalAmplitudeActualHeight.lean) uses the absolute
coefficient of the actual normalized log numerator at degree $j<k$.
For larger degrees the reader uses zero, so the optional Poisson check
only uses frequencies within its proved factorial and tail bounds.
The [scalar comparison](RationalAmplitudeRadial.lean) interprets the
accepted log budget using the selected physical radius and a positive
pole gap $\delta\le1/2$. With $S=\pi/r$ and actual coefficient cost $U$,
its conclusion is

$$
\frac{2r}{S\delta}e^U(r/R)^n<e^{-5}.
$$

The [cutoff and height selection](RationalAmplitudeSelection.lean) uses
all 492 cutoffs, with contiguous real intervals from zero through 315.
It obtains these domain bounds directly from $20k\le n<10000$ and
$1\le n(\pi/r)^2$. The [actual endpoint](RationalAmplitudeActual.lean)
uses the original cutoff-log coefficient identity and the checked
lattice and Poisson bounds. The exponent $n$ is the old size.

To generate the interval selection files after the arithmetic layers:

```sh
python3 -B "$topic/generate_amplitude_selection.py" "$build"
```

With `IntermediateTwoCircles`, `IntermediateLatticeBound`,
`IntermediateFrequencyBound`, and `NumeratorCutoffAdapter` supplied on
the same `LEAN_PATH`, compile `RationalAmplitudeRadial`,
`RationalAmplitudeActualHeight`, and `RationalAmplitudeSelection`.
In the generated directory compile `RationalAmplitudeCheckedCutoffs`,
the thirteen `RationalAmplitudeHeightBatch*.lean` files, and
`RationalAmplitudeAllHeights`. Then compile
`RationalAmplitudeActual.lean` and inspect the axiom report on
`actualIntermediateTwoCircleBudget`.

### Native component replay

At source commit `ba9e752`, `actualHeightCoefficients` and
`ScalarBox.twoCircleBudget` compiled with warnings treated as errors
on the Lean 4.33.1 and mathlib pins above. Each axiom report lists
`propext`, `Classical.choice`, and `Quot.sound`. These checks cover
the interpretation of individual height traces and accepted scalar
boxes. The uniform endpoint combines both with the checked selectors
and a frequency bound for the literal coefficients.

### Scope review

An independent agent checked the size, height and cutoff limits, including the
adjacent height endpoints and all degrees from $1$ through $k-1$. The reviewer
multiplied out the three terms for the prefactor $2r^2/(\pi\delta)$ and compared
the radius penalty with the actual lower radius bound in both branches.
The lower logarithmic estimate gives the charge for the old exponent $n$.
The reviewer also checked the identity with the original cutoff-logarithm
coefficient. This was a source and mathematical scope review.
