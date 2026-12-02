# Scaled original Fourier trace

[`original_fourier_boundary_pair_of_scaled_trace`](OriginalWideScaledTraceBoundary.lean)
uses the same circle for both adjacent sizes. It assumes a pointwise bound
for the original normalized trace by $S/100$, where $S=\pi/r$ and
$r=|s+\pi i|$. The bound on the normalized Fourier integral applies separately
at both frequencies. Since $r/R\le1$ and $|s/r|\le1$, the adjacent term is at
most $2S/100$. The old term is at most $S/100\le1/100$.

## Verification

The [hosted build](https://github.com/ProgramComputer/open-math-research/actions/runs/46958130581)
passed at source commit `a1a46f85b06599e064d96a87813f49f024f9d4a8` on Lean
4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and
mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The check compiled
122 repository modules against the common pin and replayed
`RepositoryFourierPairedRows` and `OriginalWideScaledTraceBoundary` with
Lean's bundled checker. The four audited declarations used only
`propext`, `Classical.choice`, and `Quot.sound`. An agent-assisted
audit matched the retained log against all planned source and staged hashes,
the three frozen imports, both replay exits, and all four axiom reports.

The retained log's SHA-256 is
`70b30dd9f138db82ff7be332f1c910461d5bf22cfae58b0498b3932737cd3bd6`.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/centered/check-scaled-trace.py --plan
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/centered/check-scaled-trace.py /tmp/lean-intermediate-scaled-trace
```
