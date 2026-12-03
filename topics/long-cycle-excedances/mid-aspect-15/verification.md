# Intermediate aspect verification

Lean checks the original fixed-cutoff quotient and unreduced rows in `RepositoryQuotientAudit.original_mid_aspect15_interlacing` for $1000\le n\le3000$ and $15k\le n\lt18k$, and in `RepositoryQuotientAudit.original_mid_aspect16_interlacing` for $3001\le n\le3995$ and $16k\le n\lt18k$. Both use the same cutoff $k$ for the original enumerators at $n,n+1$. The quotient rows strictly interlace with simple negative roots and old degree $n-2$. The original rows weakly interlace. An independent agent reviewed the exact endpoints, both counts, the common radius and the ordered original exterior witnesses. [Lean declarations](OriginalMidAspectInterlacing.lean) · [Scope review](https://github.com/ProgramComputer/open-math-research/pull/424#pullrequestreview-6162504938) · [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

## Pinned build

The Linux build passed at commit `434922d4d605957d6a871d6f4ac176a829aa8093` with Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. It reused the authenticated common-pin import archive with SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`. [Build](https://github.com/ProgramComputer/open-math-research/actions/runs/47017348466) · [Raw report](https://github.com/ProgramComputer/open-math-research/actions/runs/47017348466/artifacts/15680437601)

The reconstruction matched 327 tracked source and staged-input hashes and all 445 regenerated module hashes. The bundled Lean checker replayed 18 entry points, including the mixed ledger and the literal original endpoints. The 41 named declarations use only `propext`, `Classical.choice` and `Quot.sound`. The raw report has SHA-256 `84707c2b9e4eb19df7e9976181d04f734178ed318da3791d869e4cac4a29458d`.

Run from the verified checkout with Lean 4.33.1 on the path and a fresh build directory.

```sh
python3 -B topics/long-cycle-excedances/mid-aspect-15/generate_ledger.py
python3 -Bu topics/long-cycle-excedances/mid-aspect-15/check.py /tmp/long-cycle-mid-aspect-check
```

The half-open counts can be reproduced directly. The first band contains 5,334 pairs with $n\lt1400$ and 39,143 pairs with $1400\le n\le3000$.

```python
assert sum(n // 15 - n // 18 for n in range(1000, 3001)) == 44_477
assert sum(n // 16 - n // 18 for n in range(3001, 3996)) == 24_175
```
