#!/usr/bin/env bash
# Run in a clean Linux environment with Git, Python, curl, zstd and tar.
set -euo pipefail
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
cd "$root"
pin=dafa2cb67fde0e1308f706c8b42c87e2c7840f61
git init -q source
git -C source remote add origin https://github.com/AaKanrui/math.git
git -C source fetch --depth=1 --filter=blob:none origin "$pin"
git -C source sparse-checkout set Tuza
git -C source checkout --detach "$pin"
test "$(git -C source rev-parse HEAD:Tuza)" = 6d0f2c6d5c725faaead81fa35eb12445f71e2567
test "$(cat source/Tuza/lean-toolchain)" = 'leanprover/lean4:v4.19.0'
curl -fsSL --retry 3 -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst
sha256sum lean.tar.zst
tar --zstd -xf lean.tar.zst
rm lean.tar.zst
export PATH="$root/lean-4.19.0-linux/bin:$PATH"
cd source/Tuza
lean --version | grep 'version 4.19.0,'
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lake build >"$root/build.log" 2>&1 || { tail -100 "$root/build.log"; exit 1; }
tail -20 "$root/build.log"
lake env lean Audit.lean
printf '%s\n' 'import TuzaLean.Final' '#check Tuza.triangle_cover_bound' '#print axioms Tuza.triangle_cover_bound' > "$root/Inspect.lean"
lake env lean "$root/Inspect.lean"
git diff --exit-code -- lake-manifest.json lean-toolchain TuzaLean Audit.lean
