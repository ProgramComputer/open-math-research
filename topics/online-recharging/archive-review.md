# Online recharging proof archive review

**Passed on 26 December 2026 UTC.** This independent, agent-assisted review checked the public archive and its provenance. It did not repeat the Lean build or kernel replay.

The [version DOI 10.5281/zenodo.25651586](https://doi.org/10.5281/zenodo.25651586) resolved to [Zenodo record 25651586](https://zenodo.org/records/25651586). [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25651586) identifies version 1.0 and distinguishes it from the parent DOI. The [Zenodo badge](https://zenodo.org/badge/DOI/10.5281/zenodo.25651586.svg) displays the version DOI.

The [public record](https://zenodo.org/api/records/25651586) lists one [ZIP file](https://zenodo.org/api/records/25651586/files/online-recharging-Lean.zip/content). The download matched Zenodo’s size of 36,666 bytes and MD5 digest `c303600b491d6d90820abcae01b5a4de`. Its SHA-256 digest was `c7d796e8b7e7c4921fa455b42d0a46eec636153a325072d3a5ae8454abd9fa28`.

Every ZIP entry matched a Lean source file byte for byte in [commit 72a2da98b2fa574b9d562261b22ea0b25c172ee9](https://github.com/ProgramComputer/open-math-research/tree/72a2da98b2fa574b9d562261b22ea0b25c172ee9/topics/online-recharging/lean). Following imports from `RResolution` reached exactly the 24 archived modules, the same set compiled by `verify.sh`. All seven distinct external imports are from mathlib. No shared repository proof module was required.

The metadata credits ProgramComputer and discloses OpenAI Codex assistance. The theorem `Recharge.guarantees : Recharge.Guarantees`, Lean 4.37.1 and the Lean and mathlib revisions agree with the [verification record](https://github.com/ProgramComputer/open-math-research/blob/72a2da98b2fa574b9d562261b22ea0b25c172ee9/topics/online-recharging/verification.md). All four repository links in the metadata resolved at the verified commit, including the [build instructions](https://github.com/ProgramComputer/open-math-research/blob/72a2da98b2fa574b9d562261b22ea0b25c172ee9/topics/online-recharging/verification.md#clean-build-and-kernel-replay).
