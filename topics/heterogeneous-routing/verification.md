# Verification of the heterogeneous routing theorem

**Full Lean 4 verification for arbitrary parallel links, including the two-type case in [Brun and Doncel, section 6.3, p. 223](https://link.springer.com/content/pdf/10.1007/s10479-025-06648-y.pdf#page=21).** Checked 21 December 2026.

## Specification and scope

A separate agent wrote [MixedQuestion.lean](lean/MixedQuestion.lean) directly from the problem, without importing proof modules. SHA-256 `5713af48789d6a12b1445289e9bf9870a77779cf1a7778261a6250a0250cd646`. A profile's row sums specify demands. The functions `load` and `cost` give aggregate link traffic and the paper's aggregate formula for total cost. `Nash` tests every nonnegative reallocation preserving a user's demand, including to empty links. `Regular` assumes strict increase, convexity and a continuous derivative on the nonnegative half-line. It uses only the one-sided derivative at zero. Link-specific positive coefficients are absorbed into the functions.

[Mixed.resolution](lean/MixedResolution.lean) proves `Mixed.Claim`. It constructs a symmetric equilibrium at every positive total, requires only equal demands in comparing with **any** symmetric equilibrium, and compares with **every** nonnegative Nash profile of the same total. The original two-type model is included. No common shape, strictly positive initial derivative or common set of used links is required.

[Mixed.classification](lean/MixedResolution.lean) additionally identifies the unique aggregate maximizing loads, proves strictness at all other equilibrium loads, and characterizes exactly which row sums admit a maximizing equilibrium. The formal [Band inequalities](lean/MixedBand.lean) express the finite collection of linear lower and upper bounds directly. The closed-interval notation in the written proof collects these bounds. The model does not need an existence theorem at every nonmaximizing demand vector for the maximum over Nash profiles to be attained. General existence for arbitrary asymmetric demands, division by a planner cost, and the [worked example](example.md) are outside the formal claim.

## Argument and reviews

- [Marginal equivalence](lean/MixedDeviation.lean) derives the necessary and sufficient inequalities from actual unilateral deviations.
- [Balancing](lean/MixedBalance.lean) constructs loads by a continuous inverse and intermediate values. [Uniqueness](lean/MixedUnique.lean) compares aggregate loads at fixed user demands.
- [Price ordering](lean/MixedPrices.lean) and the [strict comparison](lean/MixedComparison.lean) compare social costs without a common latency function.
- [Necessity](lean/MixedNecessary.lean) and [sufficiency](lean/MixedSufficient.lean) establish the criterion for all maximizing splits.

The [independent reconstruction](independent.md) checked the source question and all eleven Lean modules. A separate [blind reviewer](blind.md) received the original question, primary source, anonymous written proof and modules, with no earlier assessments or authorship information. Both reviews were agent-assisted. An additional [priority review](prior-reduction.md) checked the earlier implication for the two-type special case. The two mathematical reports give the scope of the proof, independent of priority. Formula layout was adjusted for GitHub after review. All reviewed Lean files were unchanged. See the [source notes](literature.md) for priority and scope.

## Build and replay

Start at the repository root with an unused destination, Bash, Git, Python 3.10 or newer, `sha256sum` and a complete stable Lean distribution. With elan installed, run

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/heterogeneous-routing/lean/verify.sh /tmp/mixed-check
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.1/environment.sh) to check the compiler revision, clone the pinned mathlib tag and build the imported modules. It checks dependency revisions and tracked source cleanliness against the manifest. `MATHLIB_SRC` may point to a matching checkout. The [Linux workflow](../../.github/workflows/heterogeneous-routing.yml) sets `USE_MATHLIB_CACHE=1` to fetch available compiled imports before the build. The script defaults to a source build on a fresh checkout.

| Component | Exact revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib v4.37.1 and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Exporter and official checker | Lean release binaries, `lean4export` format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled revisions](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt) |

The driver compiles `MixedQuestion` first and exports `Mixed.Claim` before compiling any proof module. It then exports `Mixed.resolution` and requires the entire statement export to be a byte-for-byte prefix. The [closure audit](../../shared/lean/release-4.37.1/check.py) requires the theorem type to be the standalone constant itself, including its definition in the dependency graph. The exact exports are replayed with `leanchecker --from-export`, the independent Rust kernel `nanoda_bin` with [restricted axioms](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import`.

## Outcomes

The clean macOS build used the pinned checkout with warnings as errors. All eleven modules compiled. Both `#print axioms Mixed.classification` and `#print axioms Mixed.resolution` returned exactly `propext`, `Classical.choice` and `Quot.sound`. No placeholder or custom axiom is used.

- The [standalone statement digest](statement-linux.txt) covers 59,218,500 bytes. They matched the entire prefix of that length of the proof export. SHA-256 `bce5cb6f5d120a2b0cd9d70d89d430f00d7dcdf391c96dee3da5c3f6270982c0`.
- The [closure report](audit-linux.json) found `Mixed.resolution : Mixed.Claim`, 19,220 reachable declarations and the same three axioms. The export SHA-256 is `8589b4479be391f216f5964423e80747d5936d10fcc937f30b0c3c007f6557c1`.
- The Lean kernel accepted the exported solution. Nanoda reported 19,220 declarations with no errors and Lean4Lean reported 17,920 checked. These counts are the respective tools' own output on the same file.

Compare the audit and standalone statement digest with the recorded ones using

~~~sh
cmp topics/heterogeneous-routing/audit-linux.json /tmp/mixed-check/summary.json
cmp topics/heterogeneous-routing/statement-linux.txt /tmp/mixed-check/statement.log
~~~

For a source archive use the exact verified commit for the shared configuration and verification driver. Extract the eleven `Mixed*.lean` files into `topics/heterogeneous-routing/lean/` and run the same build in a fresh destination.
