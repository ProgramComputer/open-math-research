# Verification of the planar gauge construction

The development build proves [`Needle.resolution`](lean/GaugeResolution.lean) with type [`Needle.Claim`](lean/GaugeQuestion.lean). The standalone specification uses explicit Euclidean disk covers for both gauges. Stable compilation, statement comparison and replay results are pending.

## Reproduction

Run from the repository root with Bash, Git, Python 3.10 or newer, `sha256sum` and the full Lean release.

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/kakeya-gauge/lean/verify.sh /tmp/gauge-check
~~~

[Shared environment](../../shared/lean/release-4.37.1/environment.sh) pins Lean `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [driver](lean/verify.sh) exports the specification before compiling the proof, compares it with the proof prefix and runs three kernel checks. Use an unused destination.
