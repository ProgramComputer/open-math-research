# Independent check of the Zenodo proof archive

**26 December 2026 · Agent-assisted review · Pass.** I compared [Zenodo version 1.0](https://doi.org/10.5281/zenodo.25650474) with the [published Lean sources](https://github.com/ProgramComputer/open-math-research/tree/9f35891b51514bc6d07fc027c9e453d9638c9a70/topics/lossy-peak-reduction/lean) for [issue #729](https://github.com/ProgramComputer/open-math-research/issues/729).

The [public record](https://zenodo.org/api/records/25650474) lists one [ZIP file](https://zenodo.org/api/records/25650474/files/lossy-peak-reduction-Lean.zip/content). Its 27,403 bytes matched Zenodo’s size and MD5. Its SHA-256 was `d50640ae317899b3f4c2973b0edefe6418fbfc3623ffc7252d736e515d98bc29`. All ZIP integrity checks passed. The 18 distinct entries match every Lean source at commit `9f35891b51514bc6d07fc027c9e453d9638c9a70` in the topic’s Lean directory by filename and byte content. There are no other entries.

I traced imports from `BResolution`, `BPowerResolution` and `BFailures`. Together they reach all 18 modules in the build driver. The seven other direct imports are mathlib modules. No shared repository proof module is needed.

The metadata matches the three recorded theorem types for `Shaving.harmonic_guarantee`, `Shaving.Power.power_guarantee` and `Shaving.alternative_failures`. It preserves the charging and reset conventions, credits Johnson, Bar-Noy, Liu and Feng for the question, and identifies ProgramComputer and the OpenAI Codex assistance. The Lean 4.37.1 and mathlib revisions agree with the [build environment](https://github.com/ProgramComputer/open-math-research/blob/9f35891b51514bc6d07fc027c9e453d9638c9a70/shared/lean/release-4.37.1/environment.sh) and [verification record](https://github.com/ProgramComputer/open-math-research/blob/9f35891b51514bc6d07fc027c9e453d9638c9a70/topics/lossy-peak-reduction/verification.md).

Both DOI links resolved to record 25650474 at review time. The [badge image](https://zenodo.org/badge/DOI/10.5281/zenodo.25650474.svg) displays the version DOI. The [concept DOI](https://doi.org/10.5281/zenodo.25650473) identifies the version family. The journal DOI and all four commit-pinned links in the metadata resolved, including the build section anchor.

This check covered the published archive and metadata. The source commit predates the repository DOI links. I checked the badge image separately and did not repeat the Lean build or kernel replays.
