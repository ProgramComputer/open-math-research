# Two-cycle determinant at smaller sizes

The original two-cycle determinant is positive for old sizes $144\le n\le192$, with $2k\le n$ and $n+1<3k$. It uses the same cutoff at sizes $n$ and $n+1$. The angle assumptions are $\sin\theta>0$, $\cos\theta\ge0$, and $n\sin^2\theta\ge6/5$. [Checked determinant](LowerSizeTwoCycleDeterminant.lean)

The isolated old cycle contributes at least $91/100$. For shared companions, split the sum at $\lfloor n/2\rfloor$. The larger companion admits the degree-36 pole bound. For the smaller one, use degree 24 when $8k\le3n$ and degree 27 when $8k>3n$. In the first range, the reciprocal weight sums are at most $1/2$ and $1/3$, and the extra successor companion has size at least $5n/8$. In the second range, the weight sums are at most $9/25$ and $13/50$, and the extra companion has size at least $n/2$. The exact reserves are $45529/1560000$ and $144699/1000000$. [Original cycle projection and kernel bounds](../two-cycle-determinant/README.md)

The same eight-coefficient exterior intervals now complete the literal proof at cutoff 49 for old sizes 144 and 145. Lean proves strictly interlacing simple negative quotient roots and weak interlacing of the original rows. [Paired original theorem](LowerSizeTwoCycleProofK49.lean) in `RepositoryQuotientAudit.LowerSizeTwoCycleCutoff49.original_pairs` · [Exterior and middle transfer](LowerSizeTwoCycleCertificate.lean)

Across the 1,328 candidate pairs at old sizes 144 through 191, an independent implementation of the cycle-of-least-label count reproduced all 5,312 exterior windows and 15,936 strict rational checks. The ordered window digest is `51fd645e09d134a319828aea876559ca32029969bf1ebff5e6036e52c595e453`. The complete Lean interlacing conclusions in this package cover the two cutoff-49 pairs.

## Reproduce

Use Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
folder=topics/long-cycle-excedances/lean/finite-two-cycle-lower
python3 -Bu "$folder/generate.py" 49 144 145 --output /tmp/lower-two-cycle-inputs
python3 -Bu "$folder/check.py" /tmp/lower-two-cycle-proof
```

The [pinned check](https://github.com/ProgramComputer/open-math-research/actions/runs/47007688583) at `93861bb5fc7d3eef0005457423fe321732d96604` compiled 66 modules, replayed five, and audited five declarations. The middle determinant, the interval transfer, and the original cutoff-49 conclusions use only `propext`, `Classical.choice`, and `Quot.sound`. The final raw log has SHA-256 `8026dc29570968a8abe8b40601c2ed899e585b9b7d4e8a5c328a437ed4baa78f`.
