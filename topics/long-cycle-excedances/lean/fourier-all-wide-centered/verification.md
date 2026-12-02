# Verification of the centered rows for every cutoff above seven

Lean 4.33.1 checked `RepositoryQuotientAudit.original_all_wide_centered_rows` at `8ea8636a1b676b3281a247b278a81ae2ebd88c7e`. The quantified sizes satisfy $k\ge8$, $n\ge10000$ and $48k\le n$. For $s\ge0$ and $n\pi^2\ge s^2+\pi^2$, both phase errors hold simultaneously. At an old zero the product of the original successor with the imaginary part of the principal term is positive. This includes $s=0$. The transfer to the full ordered root lists is a further step. [Formal statement](RepositoryAllWideCenteredRows.lean) · [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46880356321)

The proof splits at cutoff 100. For $8\le k\le99$ it uses the existing signed minor-residue sums and both checked Fourier boundary bounds for the same original row. At $k\ge100$ it invokes the verified large-cutoff statement. I compared both branches at their endpoints and checked that the common wrapper uses the same contour, numerator, normalization and negative evaluation point for the adjacent rows. [Common proof and large-cutoff review](../fourier-centered/README.md) · [Finite-cutoff boundary](../fourier-small-boundary/verification.md)

The pinned Linux compiler commit was `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib was `0df444a360eaa60ab8c11dca51a86af692955474`, and the frozen release from Bowen Zuo was `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The source review reproduced all 147 repository inputs across 145 distinct modules, including eight zero-fuzz port patches, and checked eleven upstream hashes against the earlier verified inputs. The bundled kernel checker replayed 113 modules. The 265 distinct declaration reports in the repository namespaces and the 21 other reports listed only `propext`, `Classical.choice` and `Quot.sound`.

The report ZIP matched GitHub’s SHA-256 digest `0183453cdecbb8d1529f9e34ac1474d8740ed2c63e7a51a86c48bc384b3403da`. Its log has SHA-256 `ea2deb59fc75191b675406f50040f60dd8e0a2a011c1dd02d2b913bc3273a62e`. The earlier production run stopped at the successor-frequency elaboration in the shared original-row wrapper. The corrected theorem compiled in the successful run. [Build artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46880356321/artifacts/15604302981)

Run from the repository root with the pinned Linux compiler and a fresh destination directory.

~~~sh
python3 -Bu topics/long-cycle-excedances/lean/fourier-all-wide-centered/check.py /tmp/all-wide-centered
~~~
