#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean --version | grep 'version 4.37.1,'
lean -DwarningAsError=true -o "$out/UniformBound.olean" UniformBound.lean
LEAN_PATH="$out" lean -DwarningAsError=true Audit.lean | tee "$out/audit"
for lemma in fiveVertices starRate groupImprovement residualGain fromCounts fromSwitches; do
  grep -Fxq "'TuzaUniform.$lemma' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit"
done
