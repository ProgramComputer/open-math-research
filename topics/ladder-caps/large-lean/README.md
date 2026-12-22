# Lean proof for caps of at least 266

`CapSum.large_cap_witness` gives a width $n$ satisfying $2s\le 5n$ and $2n\le s$ for which the original ladder polynomial fails to split over the reals. The [graph correspondence](../graph/README.md) identifies the marked correction with the original packing enumerator in this width range.

`CapPotential`, `CapTelescope`, and `CapConvergence` identify the length-weighted signed marked series. `CapLower` obtains the normalized lower bound from its coefficient recurrence. `SignedOutside` bounds both omitted width ranges. `CapAggregateGlue` applies the upper bound that would hold if every row in the weight window split.

Run from the repository root. The staging script uses the repository's pinned publication toolchain and mathlib.

```sh
stage=$(mktemp -d)
bash topics/ladder-caps/large-lean/prepare.sh "$PWD" "$stage"
bash topics/ladder-caps/finite-lean/cache.sh "$stage" "$PWD/shared/lean/publication/lake-manifest.json"
bash topics/ladder-caps/large-lean/build.sh "$stage"
```
