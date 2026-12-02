# Original-row determinant at cutoff 1667

Lean checks `RepositoryQuotientAudit.original_small_aspect_determinant_at_1667` in [SharpSmallAspectDeterminant.lean](SharpSmallAspectDeterminant.lean). If $k\ge1667$, $2k\le n\le4k$, $\sin\theta>0$, $\cos\theta\ge0$, and $n\sin^2\theta\ge6/5$, then the scaled determinant for the actual original rows is greater than $33671/10^6$.

The product expansion and principal estimates retain the earlier upper-six envelope. The nonprincipal and multiple-primitive cutoff pole moments use the physical upper aspect $X=3$ or $X=4$. The cutoff-bin support $4(\ell-1)<b$ and $b+5\le5X$ also uses the physical endpoints. The actual angle gives $(k\sin\theta)^2\ge(6/5)k/X$, so the additional cutoff scale is at most $706749/10^6$ or $816084/10^6$. The two rational margins against $54/55$ are $52291/10^6$ and $33671/10^6$. The principal auxiliary size is $6k$, with the convolution still evaluated at actual $n$.

An independent agent review reconstructed all 241 ledger coefficients and obtained the two margins above by rounding each of the five costs up. The review checked the determinant statement and scope separately from the hosted compile. [Independent arithmetic review](https://github.com/ProgramComputer/open-math-research/pull/366#pullrequestreview-6154425422)

The focused build uses Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 -Bu topics/long-cycle-excedances/lean/small-aspect-interlacing/check-sharp-small-aspect.py /path/to/new/staging-directory
```

The workflow retrieves the authenticated import archive from the pinned common build. The command can use `--import-archive /path/to/quotient-import-objects.tar.zst` with that archive, or build the frozen imports from source. Both paths compile the terminal theorem and replay it with the bundled Lean checker.

## Focused Lean build and replay

[Hosted run 46921893578](https://github.com/ProgramComputer/open-math-research/actions/runs/46921893578) passed at commit `c4ecad05083dde7a94318fcdeebfbb690deec613`. Its 147 repository source hashes and 147 compiler-input hashes each match the files in the focused dependency plan. Four modules replayed with the bundled checker, including the terminal determinant, and the audit covered 12 declarations. The terminal axiom list is exactly `propext`, `Classical.choice`, and `Quot.sound`. The hosted log prints the complete terminal type via `#check @original_small_aspect_determinant_at_1667`.

The report has archive SHA-256 `00e6e41560e8c279dcd9afdbdc3793f265e7747c03b9f4a75b42437358ea15c6` and log SHA-256 `ce78ae869def8d80606c98d4bacd5d732b797edfded9f8787ea073a53dafe1d4`. [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46921893578/artifacts/15628798344)

The reused common import archive has SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`. A separate [focused run](https://github.com/ProgramComputer/open-math-research/actions/runs/46921803926) on `70ca087` passed with the same repository Lean bytes. Its report log SHA-256 is `cad63aa4d6f4b20cf42146f07b41c7e3e81dc64538cc5107e09993ad90346f79`.

The first focused run [46917857213](https://github.com/ProgramComputer/open-math-research/actions/runs/46917857213) failed because changing the old cutoff estimator's unfolding shape blocked the existing `dsimp` proof in `SmallAspectCutoffCosts.lean`. Commit `70ca087` restored that definition and retained a separate estimator for the sharper kernel. No ledger data changed.

The separate paired-profile driver needed the inherited `IntermediateRegularInputs` module after `LinearSlabs` in its fixed compilation order. Commit `c4ecad0` makes the one-line repair. A check of all 152 entries found each file exactly once and after all its direct repository-module imports. That driver is invoked as follows.

```sh
python3 -Bu topics/long-cycle-excedances/lean/paired-profile/check.py /path/to/new/staging-directory
```

The paired-profile driver accepts the same pinned import archive as its optional second positional argument. Its first PR run [46917960298](https://github.com/ProgramComputer/open-math-research/actions/runs/46917960298) failed with the missing import before that repair.

The earlier original-row interlacing theorem also passed its separate regression run at GitHub test merge `5c162db9670acf02f07eb56b22656d74bcbdc491`. I matched all 304 source hashes, including the 298 unchanged compiler inputs, and reproduced the six staging-port hashes. The job replayed eight proof modules and audited 20 declarations. Its report log SHA-256 is `e07fb6d1822399d3ae05f045d57bb244d5c61f3b31670af96726172d668063b4`. [Original-row interlacing regression run](https://github.com/ProgramComputer/open-math-research/actions/runs/46922167666)

After the driver repair, the paired-profile regression passed at the same GitHub test merge. I compared its 152 compiler-input hashes against the ordered driver files and verified all 152 replay exits. The job audited 245 declarations and checked the coarse ledgers. Its report log SHA-256 is `fd69c40e935191727b902418ac7656b5527f44ed7f7e4cc139dbafe08659a2b0`. [Paired-profile regression run](https://github.com/ProgramComputer/open-math-research/actions/runs/46922167808)
