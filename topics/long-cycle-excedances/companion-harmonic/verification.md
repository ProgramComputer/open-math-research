# Verification of the companion-pole ranges

The [pinned Linux build](https://github.com/ProgramComputer/open-math-research/actions/runs/47017393690) at commit `70b3e0b5ddf777dfd66ffa0111059d5920da7e67` passed on December 2, 2026 (Chicago). The proof uses Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The SHA-256 of the report archive, artifact `15681793839`, is `5f2d27b985852dcc2daf7978b34af2e955d0477b03b3117807d2a69e4b314837`.

The [driver](check.py) compiled 328 tracked prerequisites, replayed 18 selected modules and audited 42 declarations. It generated 669 Lean files, replayed `CompanionAllBoxes`, then compiled and replayed [OriginalCompanionBands](OriginalCompanionBands.lean). The source hashes of all 329 tracked modules matched the checked commit, accounting for the eight Fourier ports. The final module had SHA-256 `6256bfcaa565f9734e474f15a71c2419e2b110a51d2715d20ce20d03d867a60c`.

Both declarations in namespace `RepositoryQuotientAudit` depend only on `propext`, `Classical.choice` and `Quot.sound`. Each has the strict interlacing conclusion for the two quotients with $n-2$ old roots and weak interlacing for the two original enumerators at the same cutoff.

| Theorem | Pairs | Prior adaptive overlap | Additional pairs |
|---|---:|---:|---:|
| `original_companion_aspect13_interlacing` | 8,280 | 15 | 8,265 |
| `original_companion_aspect14_interlacing` | 11,314 | 17 | 11,297 |

The earlier closed intervals include $n=13k$ for $134\le k\le148$ and $n=14k$ for $149\le k\le165$. The upper endpoints of the two new ranges are open in aspect. Counting each pair once gives 19,562 additional pairs.

Run the [reproduction commands](README.md#reproduction) from the repository root. The final replay command in the generated project is `lake env leanchecker --verbose OriginalCompanionBands`. This is the stock Lean checker. The independent kernel audit for the joint theorem remains pending.
