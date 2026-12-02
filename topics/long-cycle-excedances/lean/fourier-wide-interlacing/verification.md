# Wide-aspect verification

## Conditional transfer

[Source commit](https://github.com/ProgramComputer/open-math-research/commit/3a24f3a74296d55ea2dbc58df371a6bf88357ed4) · [Successful hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46037818002/job/140637593566)

The build used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and the frozen upstream sources at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. It authenticated the common import archive with SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`.

From the repository root, with the pinned Lean tools on the path and a fresh build directory, run

```sh
python3 -Bu topics/long-cycle-excedances/lean/fourier-wide-interlacing/check-transfer.py /path/to/conditional-build
```

Use `--retained-imports /path/to/quotient-import-objects.tar.zst` with the authenticated artifact from [run 45917288503](https://github.com/ProgramComputer/open-math-research/actions/runs/45917288503) to reuse the common imports.

The audit compiled 164 repository modules. The bundled `leanchecker` replayed `RepositoryWidePhaseTransfer`, `FourierPhaseEntrance` and `RepositoryWideRootTransfer`. The following declarations each depend only on `propext`, `Classical.choice` and `Quot.sound`.

- `RepositoryQuotientAudit.original_wide_phase_cell_of_centered`
- `OpenMathResearch.LongCycleExcedances.wide_join_cutoff_separation`
- `RepositoryQuotientAudit.original_wide_aspect_interlacing_of_centered`

The conditional theorem uses phase cells for the interior roots and the checked exterior witnesses for the other roots. Its premise states the fixed-cutoff centered estimates uniformly over the necessary half-axis. Its conclusion is strict negative interlacing after applying `.divX` to both consecutive original permutation enumerators, together with weak interlacing of the original enumerators.

## Unconditional composition

The combined auditor uses the same pins and compiles the centered estimates and transfer in one environment.

```sh
python3 -Bu topics/long-cycle-excedances/lean/fourier-wide-interlacing/check.py /path/to/full-sector-build
```

The target declaration is `RepositoryQuotientAudit.original_wide_aspect_interlacing` in [RepositoryWideInterlacing.lean](RepositoryWideInterlacing.lean). Its theorem hypotheses are $n\ge10000$, $k\ge8$ and $48k\le n$. The conclusion gives a complete list of $n-2$ simple negative roots for the old quotient and $n-1$ for the successor quotient, with the successor supplying both outer roots. The factorization for each original row restores its simple common zero and gives weak interlacing.

[Checked source commit](https://github.com/ProgramComputer/open-math-research/commit/4c6452cdd01babedb69f4ed2f392670f87cdfcac) · [Successful hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46886803738)

The downloaded audit matched all 291 planned repository source paths and hashes, five named axiom reports and five replay exits. It reused the previously checked amplitude and numerator source ports by exact patch, and kept the centered contour and the root transfer in the same Lean environment. The final declaration and each of the four companion declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

The bundled checker replayed `FourierPhaseEntrance`, `RepositoryWidePhaseTransfer`, `RepositoryWideRootTransfer`, `RepositoryAllWideCenteredRows` and `RepositoryWideInterlacing`. The report file is `fourier-wide-interlacing.log` with SHA-256 `641485ad81e138a0f54490e95f437e72056ebc4ef210aa9211e63dacd39745b4`. The existing bounded-angular and centered Fourier regression checks also passed at the checked source commit. [Bounded-angular check](https://github.com/ProgramComputer/open-math-research/actions/runs/46886896466) · [Centered Fourier check](https://github.com/ProgramComputer/open-math-research/actions/runs/46886896260)
