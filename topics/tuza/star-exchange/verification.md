# Independent replay of the two-star condition

**Scope.** The [statement](lean/StarQuestion.lean) specifies both existence assertions and the four-coordinate lower bound. [TuzaGraph](lean/TuzaGraph.lean) uses finite sets of unordered two-element sets. A triangle is the three edges on three distinct vertices. Cover and packing witnesses express the inequality directly. A graph with a finite edge set can have extra isolated vertices in its type. Minimality requires every proper edge subset to satisfy the inequality.

[StarExchange](lean/StarExchange.lean) proves the parity argument separately for each row. [StarFinish](lean/StarFinish.lean) proves disjointness and the bound in terms of the originally specified union of coordinates. The [blind reviewer](blind-review.md) checked the original 1990 statement, reconstructed the argument and rebuilt all four modules. The terminal exchange conjecture and sufficient conditions are outside the formal claim.

## Reproduction

Use Bash, Python 3.10 or later, Git, SHA-256 tools and the [Lean 4.37.1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with its bundled checkers. Use a fresh output directory. From the repository root run

```sh
bash topics/tuza/star-exchange/lean/verify.sh /tmp/tuza-star-check
```

The [script](lean/verify.sh) uses the [pinned release environment](../../../shared/lean/release-4.37.1/environment.sh). It fetches mathlib unless a compatible clean checkout is supplied as `MATHLIB_SRC`. Expect a final `PASS` for the theorem in all three kernels. See the [hosted workflow](../../../.github/workflows/tuza-star-exchange.yml).

## Local results on 24 December 2026

The source build completed 1,431 dependency jobs. Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` rebuilt all four modules on macOS arm64 with warnings as errors. The export format and exporter were 3.1.0.

* `#print axioms Tuza.star_resolution` returned only `propext`, `Classical.choice` and `Quot.sound`.
* `leanexport StarQuestion -- Tuza.TwoStarClaim` produced [10,492,211 bytes](statement-macos.txt). This independent specification matched the proof prefix exactly.
* `leanexport StarFinish -- Tuza.star_resolution` produced the [audited export](audit-macos.json). The type was `Tuza.star_resolution : Tuza.TwoStarClaim`, with 4,716 of 4,716 declarations reachable.
* `leanchecker --from-export solution.ndjson` accepted the proof. Bundled Nanoda at `8de7e0c4ed3052745a7f8725164efd9e76d84c56` checked 4,716 declarations with no errors using the [release configuration](../../../shared/lean/release-4.37.1/nanoda.json). Bundled `lean4lean --import solution.ndjson` checked 4,272 declarations. Each checker reports its own count.
