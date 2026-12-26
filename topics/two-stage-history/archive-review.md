# Independent review of the two-stage history archive

**25 December 2026 · Agent-assisted review · Archive passes.** The version 1.0 DOI [10.5281/zenodo.25646621](https://doi.org/10.5281/zenodo.25646621) resolved to [record 25646621](https://zenodo.org/records/25646621) with HTTP 200. The distinct concept DOI `10.5281/zenodo.25646620` also resolved there at review time.

I compared the public download with [commit 3bbba2fea1b2706c318b3cb1ec526ab3b1cd0a01](https://github.com/ProgramComputer/open-math-research/commit/3bbba2fea1b2706c318b3cb1ec526ab3b1cd0a01). The sole file, `two-stage-history-Lean.zip` (68,031 bytes), passed the published MD5 and ZIP integrity checks. Its 36 entries matched the complete set of project imports including the root, byte for byte. The 26 dependencies also matched the [two-stage comparison archive](https://doi.org/10.5281/zenodo.25646014), including all 15 files in the [odd-order archive](https://doi.org/10.5281/zenodo.25634183). The ZIP comment matched the ISC `LICENSE` exactly.

The metadata credits ProgramComputer, discloses OpenAI Codex assistance and attributes the prediction to David I. Ketcheson. It correctly identifies `Threshold.history_obstruction` and its specification `Threshold.HistoryObstruction`. The Lean 4.37.1 and mathlib revisions match the build environment and verification record. All four GitHub links worked, including the clean-build heading.

One correction concerns the [pinned instructions](https://github.com/ProgramComputer/open-math-research/blob/3bbba2fea1b2706c318b3cb1ec526ab3b1cd0a01/topics/two-stage-history/verification.md#clean-build-and-kernel-replay). Step 2 names the companion theorem in the expected output. The script’s success line begins with `PASS Threshold.history_obstruction`. I checked the archive and metadata without rebuilding Lean or replaying the export.

## Reproduction

Use Git, Python 3, `shasum` and a clone containing the cited commit.

1. Download the ZIP from `files[0].links.self` in the [public API response](https://zenodo.org/api/records/25646621). Run `python3 -m zipfile -t two-stage-history-Lean.zip`. Expect no errors. Compare `shasum -a 256 two-stage-history-Lean.zip` with my independent digest.

   ```text
   dfdfea6a79b66098b0e151957e36c8f2fe09724b2b39e043cb7f89ec56c2a15b
   ```

2. Starting at `topics/two-stage-history/lean/SResolution.lean`, follow each non-Mathlib import once. Expect 10 modules there, 11 in `topics/two-stage-threshold/lean` and 15 in `topics/odd-threshold/lean`.
3. Compare the sorted ZIP names with those basenames, retaining duplicates. Compare each uncompressed entry with `git cat-file blob <commit>:<path>`. Expect identical names and bytes.
