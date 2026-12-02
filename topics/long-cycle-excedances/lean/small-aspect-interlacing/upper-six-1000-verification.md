# Aspect-four-to-six determinant at cutoff 1000

For $k\ge1000$, $4k\le n\le6k$, $\sin\theta>0$, $\cos\theta\ge0$, and $n\sin^2\theta\ge6/5$, the scaled determinant for the original adjacent permutation rows is greater than $197803/10^6$. The terminal declaration is `RepositoryQuotientAudit.original_middle_aspect_determinant_at_1000`. [Lean argument](UpperSix1000Determinant.lean)

The upper-six primitive envelope uses cutoff floor 1000, radius fourteen, and signed-star cap $228/256$ at shape $(1-1/1000)/960$. The primitive bounds are rounded upward. Lean checks all 241 linear entries against that formula and all 241 product entries against the rounded product recurrence. The subtraction for the multiple-primitive residual uses the signed-head lower bound $3/4$ at the same cutoff floor and radius. [Ledger data](../paired-profile/UpperSix1000LedgerData.lean) · [Envelope and recurrence](../paired-profile/UpperSix1000Envelope.lean)

The principal angular input uses auxiliary size $10k$. The rows and convolution use their original sizes. On the bands $4k\le n\le5k$ and $5k\le n\le6k$ the error terms use physical upper endpoints five and six, respectively. For the actual cutoff degree $t=n+1-k$ the support condition $4t\le kb\le5t$ implies $4(L-1)<b$ and $b+5\le5X$, where $L$ and $X$ are the physical endpoints. The successor increment is included in that bound.

| Physical aspect | Principal error | Nonprincipal | Regular | Single cutoff | Multiple cutoff | Margin against $54/55$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Four to five | 84835 | 129358 | 10728 | 1177 | 557917 | 197803 |
| Five to six | 27150 | 88419 | 4050 | 295 | 312033 | 549871 |

The table is in millionths. The five error terms are rounded up, and $54/55$ is rounded down. An independent recomputation generated both exact arrays and gave approximate exact margins $0.19780460904356$ and $0.54987515416920$. [Independent arithmetic and scope review](https://github.com/ProgramComputer/open-math-research/pull/381#pullrequestreview-6156153069)

## Reproduction

The focused driver uses Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 -Bu topics/long-cycle-excedances/lean/small-aspect-interlacing/check-upper-six-1000.py /path/to/new/staging-directory
```

Use the optional `--import-archive /path/to/quotient-import-objects.tar.zst` with the authenticated common-pin archive, or build the frozen dependencies from source.

## Checked result

The exact proof head `9f385d579a20416cdd3ea40a66d7adca70f376ce` passed the pinned hosted Linux check. All 150 source and staged compiler-input hashes matched without source ports. The checker replayed `UpperSix1000Envelope`, `UpperSix1000PoleCosts`, and `UpperSix1000Determinant` and audited seven declarations. The printed terminal theorem depends on exactly `propext`, `Classical.choice`, and `Quot.sound`. [Hosted proof run](https://github.com/ProgramComputer/open-math-research/actions/runs/46940368152)

The artifact archive SHA-256 is `f0faf983c7825776ada60e7dc307d98b88ce3285da9a7a56ca18e471cf328f97`. The extracted log SHA-256 is `dc690a86b9cef63e7661c432452aa07263a8561050aadaea898ade9939b5918d`. [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46940368152/artifacts/15640705729)

The first run failed on natural-number notation in the standalone array module. The next run compiled that module and the envelope, then failed because the lattice guard supplied to the shared moment lemmas had the wrong upper bound. The fixes changed the notation and restored the upper-48 guard. The arrays, radii and margins have the same values. [Initial run](https://github.com/ProgramComputer/open-math-research/actions/runs/46934964413) · [Guard failure](https://github.com/ProgramComputer/open-math-research/actions/runs/46935778549)
