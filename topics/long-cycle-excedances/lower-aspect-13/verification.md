# Lower-size aspect-thirteen verification

Lean checks `RepositoryQuotientAudit.original_lower_aspect13_interlacing` for $251\le n\lt1000$ and $13k\le n\lt20k$. The theorem uses the literal original permutation enumerators at $n,n+1$ and the same cutoff $k$. It proves strict negative interlacing after dividing both rows by their common zero, with old quotient degree $n-2$, and weak interlacing of both original rows. An independent agent reviewed the exact permutation rows, cutoff convention, quotient degree and sign orientation. [Lean declaration](OriginalLowerAspect13Interlacing.lean) · [Scope review](https://github.com/ProgramComputer/open-math-research/pull/421#issuecomment-7364175020) · [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

## Pinned build

The Linux build passed at commit `b22dff1f0d8586ec45c7f9e50d06e54f376c7006` with Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. It used the authenticated common-pin import archive with SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`. [Build](https://github.com/ProgramComputer/open-math-research/actions/runs/47015963177) · [Raw report](https://github.com/ProgramComputer/open-math-research/actions/runs/47015963177/artifacts/15677713843)

The reproduction matched all 348 tracked source and staged-input hashes and all 137 regenerated module hashes. The bundled Lean checker replayed 18 entry points, including the amplitude ledger and literal original theorem. Each of the 30 named declarations used only `propext`, `Classical.choice` and `Quot.sound`. The raw report has SHA-256 `efec18f516024b3382f5b8ec8a77a03ab7b7c44bd546c7a053cf283a546b2def`.

Run from the verified checkout with Lean 4.33.1 on the path and a fresh build directory.

```sh
python3 -B topics/long-cycle-excedances/lower-aspect-13/check_minor.py
python3 -B topics/long-cycle-excedances/lower-aspect-13/generate_amplitude.py
python3 -Bu topics/long-cycle-excedances/lower-aspect-13/check.py /tmp/omr-lower-aspect13 --complete
```

The slab contains 12,615 old-size and cutoff pairs, including nine already checked at cutoff thirteen for sizes 251 through 259. The following count uses the stated half-open aspect interval.

```python
assert sum(n // 13 - n // 20 for n in range(251, 1000)) == 12_615
```
