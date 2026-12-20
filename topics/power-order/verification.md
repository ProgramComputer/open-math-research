# Verification of the local–global theorem

**Full Lean 4 coverage of Conjecture 1.** Checked on 20 December 2026. The original [conjecture](https://arxiv.org/pdf/1304.6188v5#page=4) uses [strict local comparison](https://arxiv.org/pdf/1304.6188v5#page=8). See the [source notes](literature.md) on the distinction between this and a weak endpoint convention.

## Statement and review

A separate specification agent wrote [PowerQuestion.lean](lean/PowerQuestion.lean) from the original problem without importing any proof code. Its SHA-256 is `58d265c0b318d03778ba3fa93f91d799ad5e9ce4279c94df878561208499d8a1`. It defines positive processing times, nonnegative weights, cumulative weighted power cost from an arbitrary start, and strict local precedence at every nonnegative start. Global precedence requires a cheaper permutation for every occurrence of the reversed pair, with arbitrary surrounding lists. This is equivalent to excluding that pair order in any optimum, because a list is optimal precisely when no permutation costs less. Occurrences with identical data may be assigned distinct labels without changing costs.

[PowerOrder.resolution](lean/PowerResolution.lean) proves `PowerOrder.Claim` for all positive real exponents. [Necessity](lean/PowerConverse.lean) uses a heavy prefix job. Sufficiency uses [shorter jobs](lean/PowerShort.lean), [convex prefix comparisons](lean/PowerPrefix.lean), and [the concave exchange](lean/PowerMixture.lean) based on [three secants](lean/PowerSecant.lean). The proof of `PowerOrder.concave_step` explicitly uses the two orders in the [written proof](proof.md). Its type asserts existence of a cheaper permutation at the given start without naming the alternatives. The full conjecture only needs existence. The optional distinct-context corollary and [benchmark](measurement.md) are outside the formal claim.

The [independent reconstruction](independent.md) and [fresh blind review](blind.md) were agent-assisted. The blind reviewer received the source references, anonymous argument and thirteen modules without authorship, previous verdicts or confidence assessments. Both checked correspondence with the original and found no substantive gap. These reviews are separate from human peer review.

## Build and replay

Start at the repository root with an unused destination, Bash, Git, Python 3.10 or newer, `sha256sum` and a complete stable Lean distribution. With elan installed, run

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/power-order/lean/verify.sh /tmp/order-check
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.1/environment.sh) to check the compiler revision, clone the pinned mathlib tag and build the imported modules. It checks dependency revisions and tracked source cleanliness against the manifest. `MATHLIB_SRC` may point to a matching checkout. The [Linux workflow](../../.github/workflows/power-order.yml) sets `USE_MATHLIB_CACHE=1` to fetch available compiled imports before the build. The script defaults to a source build on a fresh checkout.

| Component | Exact revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib v4.37.1 and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Exporter and official checker | Lean release binaries, `lean4export` format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled revisions](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt) |

The driver compiles `PowerQuestion` first and exports `PowerOrder.Claim` before compiling any proof module. It then exports `PowerOrder.resolution` and requires the entire statement export to be a byte-for-byte prefix. The [closure audit](../../shared/lean/release-4.37.1/check.py) requires the theorem type to be the standalone constant itself, including its definition in the dependency graph. The exact exports are replayed with `leanchecker --from-export`, the independent Rust kernel `nanoda_bin` with [restricted axioms](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import`.

## Outcomes

The clean macOS build used the pinned mathlib checkout, with warnings treated as errors. All thirteen modules compiled. Both `#print axioms PowerOrder.concave_step` and `#print axioms PowerOrder.resolution` returned exactly `propext`, `Classical.choice` and `Quot.sound`. No placeholder or custom axiom is used.

- The [statement export](statement-linux.txt) matched the first 75,818,782 bytes of the proof export. Its SHA-256 is `9564514ad3d089cb83ea760753c5435aee99716f0b1296bd5473c83fbdd5c572`.
- The [export audit](audit-linux.json) found 29,474 reachable declarations, the same three axioms, and type `PowerOrder.resolution : PowerOrder.Claim`. Proof export SHA-256 is `4b16bf7531729f27182dd0e861b8ed55cf954925ad983467ca76c53841ede7df`.
- The default Lean kernel accepted the solution. Nanoda reported 29,474 declarations with no errors. Lean4Lean reported 27,952 declarations checked. These counts are the checkers' own output for the same file.

To compare a replay against the recorded exports run

~~~sh
cmp topics/power-order/audit-linux.json /tmp/order-check/summary.json
cmp topics/power-order/statement-linux.txt /tmp/order-check/statement.log
~~~

To rebuild a source archive, check out the verified repository commit for its drivers, shared configuration and pins. Extract the thirteen `Power*.lean` files into `topics/power-order/lean/` and run the same commands with a fresh destination.
