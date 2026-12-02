# Original cutoff-thirteen adjacent root lists

Let $E_{n,13}(t)$ count permutations of $n$ labels whose cycles all have length at least 13 by strict excedances. For each lower size $251\le n\le259$, the original quotient polynomials $E_{n,13}(t)/t$ and $E_{n+1,13}(t)/t$ have simple strictly negative zeros and strictly interlace. The successor supplies both outer zeros. Restoring the two polynomials' shared simple zero gives weak interlacing of the original polynomials. [Original Lean theorem](OriginalCutoff13Interlacing.lean)

The proof joins five ordered exterior roots per pair to the 239 exact dyadic windows and the succeeding analytic cells. The dyadic windows cover ranks 6 through 31 for lower sizes 251 through 254 and ranks 6 through 32 for lower sizes 255 through 259. The packed sign checker, geometric placement and rank authentication use one ordered list of original rows and endpoint pairs. The high-angle determinant supplies a signed singleton in every complete cell from the entrance through the center. The reciprocal root-list theorem handles the central sign and the full quotient degrees. [Exterior roots](../../small-row-windows/OriginalFiniteExterior.lean) · [Archive criterion](archived-rank-criterion.md) · [Signed archive windows](cutoff13-windows-verification.md) · [High-angle determinant](../../intermediate/high-angle-principal-budget.md)

## Verification

```sh
folder=topics/long-cycle-excedances/lean/angular-interlacing
git fetch --no-tags --depth=1 origin 97b252e4e9a8c53cda29bff6c95fb0bcbd8d8c37
python3 -Bu "$folder/check-cutoff13-interlacing.py" --plan
python3 -Bu "$folder/check-cutoff13-interlacing.py" /tmp/omr-cutoff13-interlacing
```

The geometry generator reads the historical archive commit named above. The composed check authenticates the 239 original inputs, checks all 956 whole-polynomial signs using the adaptive packed recurrence, checks both endpoints lie inside their intended phases, and verifies the exact contiguous ranks. It then builds the literal exterior and high-angle sources and replays the original quotient interlacing theorem. [Reproduction driver](check-cutoff13-interlacing.py)

The build at `2c5ff9056c0543903e9b408b96bec2d9c80b04cc` used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The exact sign stream has SHA-256 `7c6ce6fe7a7612ffc71e299c7a2ef2049fe71e1db09f0b360383b3c2ff24f739`. The last stage checked 221 repository modules and replayed `OriginalCutoff13Interlacing`. `cutoff13_rank_list_identity` is axiom-free. `original_cutoff13_interlacing` uses `propext`, `Classical.choice`, and `Quot.sound`. The report has SHA-256 `f80a28a0b3eec4530032e897d747f1ff4a8750e491de9e5f8550a5a97d65f85f`. [Hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/46984883722) · [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46984883722/artifacts/15662727125)

## Independent scope review

An agent-assisted reviewer checked the exact archive identity, the signs on the literal rows, and the transfer to the full root lists at `2c5ff90`. The rank records and their two dyadic endpoints are definitionally identical on the two inputs. The four signs use lower size $n$ and successor size $n+1$ at a common cutoff, and the dyadic windows are strictly inside the lower-size cells. The exterior proof and the checked cells from the entrance to the center supply every remaining hypothesis for the nine pairs. [Review and source discussion](https://github.com/ProgramComputer/open-math-research/pull/419)
