# Independent archive review for EV charging sensitivity

**Pass, 28 December 2026.** A fresh agent-assisted review used anonymous public requests and independent file comparisons. [Version 1.0, DOI 10.5281/zenodo.25721152](https://doi.org/10.5281/zenodo.25721152) resolves to the published [Zenodo record](https://zenodo.org/api/records/25721152). [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25721152) confirms the version and creator. The concept DOI ends in 25721151. The credit to ProgramComputer and disclosure of OpenAI Codex assistance agree with the manuscript.

## Source integrity

The [ZIP](https://zenodo.org/api/records/25721152/files/ev-sensitivity-Lean.zip/content) has 13,511 bytes. Its SHA-256 is `b5b889ff8cc63f10b735371667c92b60dbad462287732785dde035c53422c70f`. Its MD5 matches Zenodo’s `9259ce049680eaa50076075462a4e8e0`. All ZIP entry integrity checks passed. The archive comment carries the repository’s ISC license.

I followed imports from `LResolution` in [commit `f880749152521ca7923fe6c3755eaacba345b5e3`](https://github.com/ProgramComputer/open-math-research/commit/f880749152521ca7923fe6c3755eaacba345b5e3). I checked raw GitHub sources against the commit tree’s blob IDs and compared each file byte for byte with the corresponding ZIP entry. The ZIP contains exactly the nine required repository modules, totaling 30,368 uncompressed bytes.

- `topics/ev-sensitivity/lean` supplies `LResolution`, `LBounds`, `LFamily`, `LSupport`, `LQuestion` and `LUtility`.
- `topics/ev-line/lean` supplies `EDeriv`, `ERoot` and `EQuestion`.

## Scope and reproducibility

The declaration and export record agree on `Sens.resolution : Sens.Counterexample`. For one admissible utility and one positive center on a fixed four-station tree, every positive radius and proposed Lipschitz constant admit a pair of positive populations in the ball whose unique optimal aggregate loads violate the bound. Both have rank-one witnesses. This concerns the simplified AC model with path ratios $2,1,1$. The constant-ratio variant, fluid uniqueness, operational performance and general square-root upper bound lie outside the formal claim.

The pins agree with the repository, the Lean release and mathlib’s toolchain file. Lean 4.37.1 is `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. All four GitHub links in the metadata returned HTTP 200, including the [verification record and build section](https://github.com/ProgramComputer/open-math-research/blob/f880749152521ca7923fe6c3755eaacba345b5e3/topics/ev-sensitivity/verification.md#clean-build-and-kernel-replay). I confirmed the section anchor. The journal DOI redirected to a publisher page that returned HTTP 403. [Crossref](https://api.crossref.org/works/10.1287/stsy.2021.0084) confirmed the citation and the [university copy](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=9) returned HTTP 200.

This audit checks archive integrity and scope. I did not rerun the Lean build or kernel replay, or repeat the mathematical review.
