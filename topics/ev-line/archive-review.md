# Independent archive review · 27 December 2026

**Pass.** An independent agent-assisted review used public, unauthenticated requests. The [version DOI](https://doi.org/10.5281/zenodo.25691081) resolved to [Zenodo record 25691081](https://zenodo.org/records/25691081). The [public API](https://zenodo.org/api/records/25691081) reported version 1.0 as published and open.

I downloaded [`ev-line-Lean.zip`](https://zenodo.org/api/records/25691081/files/ev-line-Lean.zip/content) afresh. Its 8,145 bytes and MD5 `7fd6ee7bcd9ebc8908b10ba5877f214d` match Zenodo. Its SHA-256 is `7b36668f1c2dced249080394aeff8c3c0f7cb6d0d658d4da784a65a791187842`.

I compared each entry byte for byte with the [Lean sources](https://github.com/ProgramComputer/open-math-research/tree/7b287326da1567d89d2d54f94746fb54e8a87a83/topics/ev-line/lean) at commit `7b287326da1567d89d2d54f94746fb54e8a87a83` and checked the Git blob IDs against the public tree. All five matched. The ZIP contains only these files. Its comment matches the repository’s ISC license.

| File | SHA-256 |
|---|---|
| `EDeriv.lean` | `015387e924d8726e30e93107776ca04a59b7ea25e79c204641e392565332bb2b` |
| `EQuestion.lean` | `a02d215ab5107e881d5e0682736d7060ce0a70f99f630d52dd642864bfec9e58` |
| `EResolution.lean` | `83660a854ad508a6e46a004a00471c2f92a34e64c61a5450b8024c4391ba1143` |
| `ERoot.lean` | `b48bf485f56ddb5862477dde1ac8a034f39d439e4fc0def92dbf7023169dfe14` |
| `ESupport.lean` | `981c871a40ac684c6995687c5fa9da2ef67c4019e7fcc7828ee3d845ccb5752a` |

`EResolution` imports `EDeriv` and `ESupport`. Both import `ERoot`, which imports `EQuestion`. All other explicit imports come from mathlib. No shared repository proof module is missing.

The metadata credits ProgramComputer and discloses OpenAI Codex assistance. It names `EV.resolution : EV.Counterexample`, consistent with the source and [export record](https://github.com/ProgramComputer/open-math-research/blob/7b287326da1567d89d2d54f94746fb54e8a87a83/topics/ev-line/export.json). The example uses station-specific voltage floors and square-root utility in both the original and relaxed programs. The paper’s extended family is outside the formal claim.

The Lean 4.37.1 revision `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` agree with the [build environment](https://github.com/ProgramComputer/open-math-research/blob/7b287326da1567d89d2d54f94746fb54e8a87a83/shared/lean/release-4.37.1/environment.sh). The [verification record](https://github.com/ProgramComputer/open-math-research/blob/7b287326da1567d89d2d54f94746fb54e8a87a83/topics/ev-line/verification.md), [build instructions](https://github.com/ProgramComputer/open-math-research/blob/7b287326da1567d89d2d54f94746fb54e8a87a83/topics/ev-line/verification.md#clean-build-and-kernel-replay), [topic README](https://github.com/ProgramComputer/open-math-research/blob/7b287326da1567d89d2d54f94746fb54e8a87a83/topics/ev-line/README.md) and [review](https://github.com/ProgramComputer/open-math-research/blob/7b287326da1567d89d2d54f94746fb54e8a87a83/topics/ev-line/blind-review.md) returned HTTP 200. I checked that the rendered build anchor exists.

This review checked archive integrity, attribution and scope. I did not rerun Lean or the independent kernels.
