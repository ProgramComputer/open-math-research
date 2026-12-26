# Independent check of the two-stage proof archive

**25 December 2026 · Agent-assisted review · Pass.** The version 1.0 DOI [10.5281/zenodo.25646014](https://doi.org/10.5281/zenodo.25646014) resolved to [Zenodo record 25646014](https://zenodo.org/records/25646014) with HTTP 200. The public API lists a distinct concept DOI, `10.5281/zenodo.25646013`.

I downloaded the only file, `two-stage-threshold-Lean.zip` (55,497 bytes), and checked its published MD5 and all ZIP entries. I computed the following SHA-256 digest independently.

```text
279b2da2b5793638f91bc1f103f3fc0bb3a15f1db99edda76e4d92392e5b51b2
```

Starting at `GComparison.lean` in [commit 16c8f7a08b7d539ceb0bf439a08601be47ea59d7](https://github.com/ProgramComputer/open-math-research/commit/16c8f7a08b7d539ceb0bf439a08601be47ea59d7), I followed every project import recursively. The ZIP contains exactly the 11 Lean files from `topics/two-stage-threshold/lean` and 15 from `topics/odd-threshold/lean` that this traversal reached. Each file matched its Git blob byte for byte. The 15 shared files also matched the [companion archive](https://doi.org/10.5281/zenodo.25634183). The ZIP comment reproduces the repository’s ISC license exactly.

The metadata credits ProgramComputer and discloses OpenAI Codex assistance. It names `Threshold.two_stage_comparison` and its specification `Threshold.TwoStageComparison`. The Lean 4.37.1 and mathlib revisions match the build environment and [verification record](https://github.com/ProgramComputer/open-math-research/blob/16c8f7a08b7d539ceb0bf439a08601be47ea59d7/topics/two-stage-threshold/verification.md). I checked all four repository links, including the build instructions heading.

This review checked archive integrity and metadata. I did not rebuild Lean or replay the exported proof.
