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
