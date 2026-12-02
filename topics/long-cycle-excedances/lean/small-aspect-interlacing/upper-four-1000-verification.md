# Original-row determinant at cutoff 1000

For $k\ge1000$, $2k\le n\le4k$, $\sin\theta>0$, $\cos\theta\ge0$, and $n\sin^2\theta\ge6/5$, the scaled determinant of the original adjacent permutation rows is greater than $64071/10^6$. The terminal Lean declaration is `RepositoryQuotientAudit.original_small_aspect_determinant_at_1000`. [Lean proof](UpperFourDeterminant.lean)

The linear primitive envelope uses physical upper aspect four, minimum cutoff 1000, and radius $69/4$. A signed lattice cap of $210/256$ at shape $(1-1/1000)/640$ suffices for every larger shape. All 241 rounded linear majorants are bounded by their existing upper-six counterparts, so the proof reuses the checked product recurrence and ledger. The scaled multiple-primitive residual subtracts a lower bound for the new linear coefficient, obtained by using the uniform signed-head lower bound $3/4$ and rounding the product down. [Envelope and recurrence transfer](../paired-profile/UpperFourEnvelope.lean)

The original $n$ and $n+1$ occur in the convolution and the polynomial evaluations. Only the principal angular auxiliary size is $10k$. The nonprincipal, regular, and cutoff residual terms use the physical endpoint three or four in their kernel and support.

| Physical aspect | Principal error | Nonprincipal | Regular | Single cutoff | Multiple cutoff | Margin against $54/55$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Two to three | 240088 | 102646 | 40039 | 7353 | 480148 | 111544 |
| Three to four | 102766 | 134813 | 17813 | 1839 | 660516 | 64071 |

The table is in millionths. The five error terms are rounded up, and the principal lower bound is rounded down. With the older subtraction, both exact upper cost bounds exceed $54/55$. The Lean declaration `upper_four_old_subtraction_insufficient` records that arithmetic obstruction for the same ledger and hypotheses.

## Reproduction

The focused driver uses Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 -Bu topics/long-cycle-excedances/lean/small-aspect-interlacing/check-upper-four-1000.py /path/to/new/staging-directory
```

The optional `--import-archive /path/to/quotient-import-objects.tar.zst` uses the authenticated common-pin archive. Both the original determinant and the failed budget comparison are audited in the same focused closure.

## Checked result

The exact proof head `de156ef` compiled in the pinned hosted Linux build. All 149 repository source hashes and 149 staged compiler-input hashes matched the dependency plan without content ports. The bundled checker replayed `UpperFourEnvelope`, `UpperFourPoleCosts`, and `UpperFourDeterminant`, and the driver audited eight declarations. The printed determinant and failed-budget declarations both use exactly `propext`, `Classical.choice`, and `Quot.sound`. [Hosted proof run](https://github.com/ProgramComputer/open-math-research/actions/runs/46933670797)

The report archive SHA-256 is `9e0c928338cc752bc529fc5e890bd4eb1e158a830f277249153b8082bb602bc6`. The extracted log SHA-256 is `9e261fe6c18678b4d8760a270071ba3a76731c06018351aa1766a34ef6bc7cac`. [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46933670797/artifacts/15635871853)

Earlier runs failed at the primitive numerator application, the real coercion of the physical upper aspect, and nonnegativity elaboration in the pole bounds. The corrected proof keeps the same recurrence, radii, and budget numbers. [Initial focused run](https://github.com/ProgramComputer/open-math-research/actions/runs/46928738238) · [Numerator rerun](https://github.com/ProgramComputer/open-math-research/actions/runs/46930809158) · [Shape rerun](https://github.com/ProgramComputer/open-math-research/actions/runs/46932681589)

An independent agent rebuilt the signed-head bound and all 241 coefficient comparisons, then reconstructed both budgets from the committed definitions. The exact margins are approximately $0.111546841022$ and $0.064073781662$. The older subtraction leaves the upper cost above $54/55$ by approximately $0.028290187332$ and $0.072615275238$, respectively. [Independent arithmetic and scope review](https://github.com/ProgramComputer/open-math-research/pull/376#pullrequestreview-6155993747)
